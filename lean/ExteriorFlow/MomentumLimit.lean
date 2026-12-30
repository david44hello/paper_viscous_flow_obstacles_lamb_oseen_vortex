-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.ScaledMomentum
public import ExteriorFlow.FixedApprox
public import ExteriorFlow.BoundedPair
public import ExteriorFlow.ZoomTotal
public import ExteriorFlow.TimePassage

/-! # Passing both stress and diffusion on compact tests in a fixed frame -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α β : ℝ} {v V : PathField}
    {T : ℕ → ℝ} {z : ℕ → Plane}

private theorem matrix_bound {G : Plane → Matrix2} (hc : Continuous G) (hk : HasCompactSupport G) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖G x‖ ≤ M := by
  have hs : IsCompact (tsupport G) := hk
  obtain ⟨M,h⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M|+1, by positivity, fun x => ?_⟩
  by_cases hx : G x = 0
  · rw [hx,norm_zero]
    positivity
  exact (h x (subset_closure (show x ∈ Function.support G from hx))).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

private theorem stress_limit {u : ℕ → Field} {w : Field} {ψ : Field}
    (hp : test univ ψ) (hw : localL2 w)
    (hl : ∀ R > 0, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      MemLp (u k) 2 (volume.restrict (Metric.ball 0 R)) ∧
      size (Metric.ball 0 R) 2 (u k - w) < ε) :
    Tendsto (fun k => dotIntegral univ (quadratic (u k)) (jac ψ)) atTop
      (𝓝 (dotIntegral univ (quadratic w) (jac ψ))) := by
  obtain ⟨M,hM,hb⟩ := matrix_bound (continuous_jac hp.1) (compact_jac hp.2.1)
  obtain ⟨R,hR,hsub⟩ := compact_test_ball (compact_jac hp.2.1)
  let D := Metric.ball (0:Plane) R
  have hv := hw R hR
  let A := size D 2 w
  have ha : 0 ≤ A := size_nonneg _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < M * (1+A+A) := by positivity
  filter_upwards [hl R hR 1 zero_lt_one, hl R hR _ (div_pos hε hpos)]
    with k h₁ h₂
  have h := stress_pair_difference hM.le h₁.1 hv (continuous_jac hp.1) hsub hb
  have hk := (add_size_two (g := w) (h₁.1.sub hv)).trans (add_le_add h₁.2.le le_rfl)
  rw [sub_add_cancel] at hk
  rw [Real.dist_eq]
  apply lt_of_le_of_lt h
  calc
    _ ≤ M * size D 2 (u k-w) * (1+A+A) :=
      mul_le_mul_of_nonneg_left (add_le_add hk le_rfl) (mul_nonneg hM.le (size_nonneg _ _ _))
    _ = size D 2 (u k-w) * (M * (1+A+A)) := by ring
    _ < ε := (lt_div_iff₀ hpos).mp h₂.2

theorem total_momentum_limit (hχ : Cutoff Ω χ) (hT : Zoom T) (hz : Frame α z β)
    (hl : LocalLimit Ω v T z V) {ψ : Field} (hp : test univ ψ)
    {r : ℝ} (hr : 0 < r) (hw : localL2 (planeVelocity β V r)) :
    Tendsto (fun k => momentum (rescaled Ω (velocity χ α v) (T k) (z k) r) ψ) atTop
      (𝓝 (momentum (planeVelocity β V r) ψ)) := by
  obtain ⟨hc,hk,_⟩ := lap_test_compact hp
  have h (R : ℝ) (hR : 0 < R) := zoom_total_limit hχ hT hz hl hr hR
  exact (stress_limit hp hw h).add (local_test_convergence hc hk hw h)

theorem total_momentum_bound (hχ : Cutoff Ω χ) (hT : Zoom T)
    (hl : LocalLimit Ω v T z V) (α : ℝ) {ψ : Field} (hp : test univ ψ)
    {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ r ∈ Icc s t,
      |momentum (rescaled Ω (velocity χ α v) (T k) (z k) r) ψ| ≤ C := by
  obtain ⟨M,hM,hb⟩ := matrix_bound (continuous_jac hp.1) (compact_jac hp.2.1)
  obtain ⟨R,hR,h₁⟩ := compact_test_ball (compact_jac hp.2.1)
  obtain ⟨hlc,hlk,_⟩ := lap_test_compact hp
  obtain ⟨L,hL,h₂⟩ := compact_test_ball hlk
  obtain ⟨K,hK,hm⟩ := zoom_total_bound hχ hT hl α hs ht hR
  obtain ⟨B,hB,hn⟩ := zoom_total_bound hχ hT hl α hs ht hL
  have hi : MemLp (lapTest ψ) 2 (volume.restrict (Metric.ball 0 L)) :=
    hlc.memLp_of_hasCompactSupport hlk
  refine ⟨M*K*K + B * size (Metric.ball 0 L) 2 (lapTest ψ),?_⟩
  filter_upwards [hm,hn] with k hk hk'
  intro r hr
  obtain ⟨hu,hu'⟩ := hk r hr
  obtain ⟨hv,hv'⟩ := hk' r hr
  unfold momentum
  apply (abs_add_le _ _).trans
  rw [dotIntegral_on_ball h₁, compact_test_pairing measurableSet_ball h₂]
  apply add_le_add
  · refine (bounded_matrix_test hM.le hu hu (Eventually.of_forall hb)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu' hM.le) hu' (size_nonneg _ _ _) (by positivity)
  · exact (pairing_bound hv hi).trans (mul_le_mul_of_nonneg_right hv' (size_nonneg _ _ _))

end ExteriorFlow
