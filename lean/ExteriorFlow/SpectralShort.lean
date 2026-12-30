-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # The difference of a heat orbit and its initial value -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem spectral_increment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, (1 - Real.exp (-t*x))^2 ∂μ) ≤ t * ∫ x : ℝ, x ∂μ := by
  have hbound : ∀ᵐ x ∂μ, (1 - Real.exp (-t*x))^2 ≤ t * x := by
    filter_upwards [hp] with x hx
    have hnonneg : 0 ≤ 1 - Real.exp (-t*x) := by
      apply sub_nonneg.mpr
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hx.le
    have hone : 1 - Real.exp (-t*x) ≤ 1 :=
      sub_le_self _ (Real.exp_pos _).le
    have hlin : 1 - Real.exp (-t*x) ≤ t * x := by
      linarith [Real.add_one_le_exp (-t*x)]
    calc
      (1 - Real.exp (-t*x))^2 =
          (1 - Real.exp (-t*x)) * (1 - Real.exp (-t*x)) := sq _
      _ ≤ (1 - Real.exp (-t*x)) * 1 :=
        mul_le_mul_of_nonneg_left hone hnonneg
      _ ≤ t * x := by simpa only [mul_one] using hlin
  have hmajor : Integrable (fun x : ℝ => t * x) μ := hi.const_mul t
  have hint : Integrable (fun x : ℝ => (1 - Real.exp (-t*x))^2) μ := by
    have hc : Continuous (fun x : ℝ => (1 - Real.exp (-t*x))^2) := by
      fun_prop
    refine hmajor.mono' hc.aestronglyMeasurable ?_
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  calc
    (∫ x, (1 - Real.exp (-t*x))^2 ∂μ) ≤ ∫ x : ℝ, t * x ∂μ :=
      integral_mono_ae hint hmajor hbound
    _ = t * ∫ x : ℝ, x ∂μ := by rw [integral_const_mul]

end ExteriorFlow
