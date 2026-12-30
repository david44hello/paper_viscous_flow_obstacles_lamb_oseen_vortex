-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LiftedTest
public import ExteriorFlow.LiftPair
public import ExteriorFlow.EscapeSupport
public import ExteriorFlow.TestConvergence
public import ExteriorFlow.PointCut

/-! # Testing the low-frequency estimate off a point in either frame -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α β : ℝ} {v V : PathField}
    {T : ℕ → ℝ} {z : ℕ → Plane}

theorem lifted_admissible (hχ : Cutoff Ω χ) (hT : Zoom T) (hz : Frame α z β)
    {ψ : Field} (hp : test away ψ) :
    ∀ᶠ k in atTop, test Ω (liftedTest (Real.sqrt (T k)) (z k) ψ) := by
  obtain ⟨R,_,hR,_⟩ := hχ.radii
  filter_upwards [frame_escapes hT hz hp R] with k hk
  have ht : 0 < T k := zero_lt_one.trans_le (hT.2 k)
  apply lifted_support (Real.sqrt_pos.mpr ht) _ (test_univ hp)
  intro x hx
  by_contra h
  have he := hR h
  rw [Metric.mem_ball, dist_zero_right] at he
  exact (hk _ hx).not_ge he.le

theorem fixed_approximation (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (hT : Zoom T) (hz : Frame α z β) (hl : LocalLimit Ω v T z V) :
    TestApproximation Ω v T V := by
  intro ψ hp
  let φ := fun k => liftedTest (Real.sqrt (T k)) (z k) ψ
  have ha := lifted_admissible hχ hT hz hp
  have hr (k : ℕ) : 0 < Real.sqrt (T k) := Real.sqrt_pos.mpr (zero_lt_one.trans_le (hT.2 k))
  refine ⟨φ,ha.mono (fun _ h => (test_formSpace ho h).1),?_,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [ha] with k hk
    exact (lift_size ho (hr k) _ (test_univ hp) hk).1.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [ha] with k hk
    exact (lift_size ho (hr k) _ (test_univ hp) hk).2.symm
  · intro t ht
    have hw : localL2 (V t) := by
      have hf := (hl.finite t ht).1
      rw [Measure.restrict_univ] at hf
      exact fun _ _ => hf.mono_measure Measure.restrict_le_self
    have he := local_test_convergence (u := fun k => rescaled Ω v (T k) (z k) t)
      hp.1.continuous hp.2.1 hw
      (fun R hR ε hε => (hl.strong t ht t le_rfl R hR ε hε).mono
        (fun _ h => h t ⟨le_rfl,le_rfl⟩))
    exact he.congr' (Eventually.of_forall fun k => (paired_lift ho.measurableSet
      (hr k) (z k) (v (T k * t)) ψ).symm)

theorem point_size_limit {ψ : Field} {q : ℕ → Field} (ha : pointApprox ψ q) :
    Tendsto (fun n => size univ 2 (q n - ψ)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := ha.2
  have hu : Tendsto smallScale atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one :
      (n:ℝ) ≤ smallScale n)) tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ => size_nonneg _ _ _) (fun n => (h n).2.1)
    (tendsto_const_nhds.div_atTop hu)

theorem away_density (hd : DenseTests univ) (hp : PointTests) : DenseTests away := by
  intro u hu ε hε
  obtain ⟨ψ,hψ,he,hb⟩ := hd u hu (ε/2) (by positivity)
  obtain ⟨q,hq⟩ := hp ψ hψ
  obtain ⟨n,hn⟩ := ((point_size_limit hq).eventually (gt_mem_nhds (half_pos hε))).exists
  have hf := (test_formSpace isOpen_univ (test_univ (hq.1 n))).1.1
  refine ⟨q n,hq.1 n,hf,?_⟩
  have heq : size univ 2 (u-q n) ≤ size univ 2 (u-ψ) + size univ 2 (q n-ψ) := by
    unfold size
    rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num, lpNorm_sub_comm (f := q n),
      show u-q n = (u-ψ)+(ψ-q n) by abel]
    exact lpNorm_add_le (hu.1.sub he.1) (by norm_num)
  exact heq.trans_lt (by linarith)

end ExteriorFlow
