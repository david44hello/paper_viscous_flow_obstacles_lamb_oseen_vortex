-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Form smoothing and contraction from elementary heat multipliers -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem spectral_smoothing {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) {t : ℝ} (ht : 0 < t) :
    (∫ x, Real.exp (-(2*t)*x) ∂μ) ≤ μ.real univ ∧
    (∫ x, x * Real.exp (-(2*t)*x) ∂μ) ≤ μ.real univ / t ∧
    (Integrable (fun x : ℝ => x) μ →
      (∫ x, x * Real.exp (-(2*t)*x) ∂μ) ≤ ∫ x : ℝ, x ∂μ) := by
  have h₁ : ∀ᵐ x ∂μ, Real.exp (-(2*t)*x) ≤ 1 := by
    filter_upwards [hp] with x hx
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
  have h₂ : ∀ᵐ x ∂μ, x * Real.exp (-(2*t)*x) ≤ 1 / t := by
    filter_upwards [hp] with x hx
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) ht).mpr
    nlinarith [Real.add_one_le_exp (2*t*x), mul_pos ht hx]
  have hi₁ : Integrable (fun x : ℝ => Real.exp (-(2*t)*x)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (show Continuous (fun x : ℝ => Real.exp (-(2*t)*x)) from
        by fun_prop).aestronglyMeasurable
    · filter_upwards [h₁] with x hx
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hx
  have hi₂ : Integrable (fun x : ℝ => x * Real.exp (-(2*t)*x)) μ := by
    refine (integrable_const (1 / t)).mono' ?_ ?_
    · exact (show Continuous (fun x : ℝ => x * Real.exp (-(2*t)*x)) from
        by fun_prop).aestronglyMeasurable
    · filter_upwards [hp, h₂] with x hx h
      simpa only [Real.norm_eq_abs, abs_of_pos (mul_pos hx (Real.exp_pos _))] using h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [integral_const, smul_eq_mul, mul_one] using
      (integral_mono_ae hi₁ (integrable_const (1 : ℝ)) h₁)
  · simpa only [integral_const, smul_eq_mul, div_eq_mul_inv, one_mul] using
      (integral_mono_ae hi₂ (integrable_const (1 / t)) h₂)
  · intro hi
    apply integral_mono_ae hi₂ hi
    filter_upwards [hp, h₁] with x hx he
    exact mul_le_of_le_one_right hx.le he

end ExteriorFlow
