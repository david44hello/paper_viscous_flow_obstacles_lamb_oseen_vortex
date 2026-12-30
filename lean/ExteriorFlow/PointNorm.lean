-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds

/-! # L² cost of a correction on a shrinking disk -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem small_disk_norm {E : Type} [NormedAddCommGroup E]
    {f : Plane → E} {A k : ℝ} (hk : 1 ≤ k) (hA : 0 ≤ A)
    (hf : MemLp f 2 volume) (hz : ∀ x, 2/k < ‖x‖ → f x = 0)
    (hb : ∀ x, ‖x‖ ≤ 2/k → ‖f x‖ ≤ A) :
    size univ 2 f ≤ (3 * Real.sqrt Real.pi) * A / k := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  let B := Metric.ball (0 : Plane) (3 / k)
  have hm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hfin : volume B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Plane) (3 / k)).measure_lt_top
  have hci : Integrable (B.indicator (fun _ : Plane => A ^ 2)) volume := by
    apply (integrable_indicator_iff hm).2
    exact integrableOn_const hfin.ne
  have hbound : ∀ x : Plane,
      ‖f x‖ ^ 2 ≤ B.indicator (fun _ : Plane => A ^ 2) x := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 / k
    · have hxB : x ∈ B := by
        simp only [B, Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hx (div_lt_div_of_pos_right (by norm_num) hk0)
      rw [Set.indicator_of_mem hxB]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
    · rw [hz x (not_le.mp hx), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        exact sq_nonneg A
      · rw [Set.indicator_of_notMem hxB]
  have hI : (∫ x : Plane, ‖f x‖ ^ 2) ≤ (3 / k) ^ 2 * Real.pi * A ^ 2 := by
    calc
      _ ≤ ∫ x : Plane, B.indicator (fun _ : Plane => A ^ 2) x := by
        exact integral_mono_of_nonneg
          (Eventually.of_forall fun x => sq_nonneg ‖f x‖)
          hci (Eventually.of_forall hbound)
      _ = _ := by
        rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
        change volume.real (Metric.ball (0 : Plane) (3 / k)) * A ^ 2 = _
        rw [ball_area _ (by positivity)]
  have hnorm : size univ 2 f = Real.sqrt (∫ x : Plane, ‖f x‖ ^ 2) := by
    unfold size
    rw [Measure.restrict_univ, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    rw [lpNorm_eq_integral_norm_rpow_toReal]
    all_goals
      first
      | exact hf.aestronglyMeasurable
      | norm_num [Real.sqrt_eq_rpow, one_div, Real.rpow_two]
  rw [hnorm]
  calc
    _ ≤ Real.sqrt (((3 * Real.sqrt Real.pi) * A / k) ^ 2) := by
      apply Real.sqrt_le_sqrt
      refine hI.trans (le_of_eq ?_)
      simp only [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    _ = _ := Real.sqrt_sq (by positivity)

end ExteriorFlow
