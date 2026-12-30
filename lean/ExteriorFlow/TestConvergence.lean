-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds
public import ExteriorFlow.BallAveraging
public import ExteriorFlow.Scaling
public import ExteriorFlow.ChangeVariables
public import ExteriorFlow.TransportGradient
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FormSub
public import ExteriorFlow.CompactJac
public import ExteriorFlow.TestForm
public import ExteriorFlow.FixedTests
public import ExteriorFlow.Pairing

/-! # Local strong convergence against compact test fields -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

lemma compact_test_ball {E : Type} [Zero E] {ψ : Plane → E} (hk : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ tsupport ψ ⊆ Metric.ball (0 : Plane) R := by
  have hc : IsCompact (tsupport ψ) := hk
  obtain ⟨C, hC⟩ := (hc.image continuous_norm).bddAbove
  refine ⟨max C 0 + 1, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_max_right C 0) (lt_add_one _)
  · intro x hx
    have hxc : ‖x‖ ≤ C := hC ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hxc.trans (le_max_left C 0)) (lt_add_one _)

lemma compact_test_pairing {ψ : Field} {B : Region}
    (hm : MeasurableSet B) (hs : tsupport ψ ⊆ B) (f : Field) :
    dotIntegral univ f ψ = dotIntegral B f ψ := by
  let g : Plane → ℝ := fun x => inner ℝ (f x) (ψ x)
  have heq : B.indicator g = g := by
    funext x
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx g
    · rw [indicator_of_notMem hx]
      have hz : ψ x = 0 := by
        by_contra hn
        exact hx (hs (subset_closure (show x ∈ Function.support ψ from hn)))
      simp [g, hz]
  have hi : (∫ x, B.indicator g x) = ∫ x in B, g x :=
    integral_indicator hm
  rw [heq] at hi
  unfold dotIntegral
  rw [Measure.restrict_univ]
  exact hi

private lemma compact_test_pairing_sub {B : Region} {u w ψ : Field}
    (hu : MemLp u 2 (volume.restrict B))
    (hw : MemLp w 2 (volume.restrict B))
    (hψ : MemLp ψ 2 (volume.restrict B)) :
    dotIntegral B u ψ - dotIntegral B w ψ = dotIntegral B (u - w) ψ := by
  rw [dotIntegral_eq_inner hu hψ, dotIntegral_eq_inner hw hψ,
    dotIntegral_eq_inner (hu.sub hw) hψ, ← inner_sub_left]; rfl

theorem local_test_convergence {ψ : Field} (hp : Continuous ψ) (hk : HasCompactSupport ψ)
    {u : ℕ → Field} {w : Field} (hw : localL2 w)
    (h : ∀ R > 0, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      MemLp (u k) 2 (volume.restrict (Metric.ball 0 R)) ∧
      size (Metric.ball 0 R) 2 (u k - w) < ε) :
    Tendsto (fun k => dotIntegral univ (u k) ψ) atTop (𝓝 (dotIntegral univ w ψ)) := by
  obtain ⟨R, hR, hs⟩ := compact_test_ball hk
  let B : Region := Metric.ball 0 R
  have hm : MeasurableSet B := measurableSet_ball
  have hwB : MemLp w 2 (volume.restrict B) := hw R hR
  have hψglobal : MemLp ψ 2 (volume : Measure Plane) := by
    apply hp.memLp_of_hasCompactSupport
    exact hk
  have hψ : MemLp ψ 2 (volume.restrict B) :=
    hψglobal.mono_measure Measure.restrict_le_self
  have hpos : 0 < 1 + size B 2 ψ :=
    add_pos_of_pos_of_nonneg zero_lt_one (size_nonneg B 2 ψ)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [h R hR (ε / (1 + size B 2 ψ)) (div_pos hε hpos)] with k hk'
  obtain ⟨hu, hsmall⟩ := hk'
  have hmul : size B 2 (u k - w) * (1 + size B 2 ψ) < ε :=
    (lt_div_iff₀ hpos).mp hsmall
  change dist (dotIntegral univ (u k) ψ) (dotIntegral univ w ψ) < ε
  rw [Real.dist_eq, compact_test_pairing hm hs (u k),
    compact_test_pairing hm hs w, compact_test_pairing_sub hu hwB hψ]
  calc
    |dotIntegral B (u k - w) ψ| ≤ size B 2 (u k - w) * size B 2 ψ :=
      pairing_bound (hu.sub hwB) hψ
    _ ≤ size B 2 (u k - w) * (1 + size B 2 ψ) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (size_nonneg B 2 (u k - w))
    _ < ε := hmul

end ExteriorFlow
