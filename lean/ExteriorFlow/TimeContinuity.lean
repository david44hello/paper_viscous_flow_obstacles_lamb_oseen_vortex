-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Convolution

/-! # Hölder control of time increments after parabolic scaling -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma half_kernel_zero {h : ℝ} (hh : 0 < h) :
    (∫ x in (0 : ℝ)..h, 1 / Real.sqrt x) = 2 * Real.sqrt h := by
  calc
    _ = ∫ x in (0 : ℝ)..h, x ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hh.le] at hx
      change 1 / Real.sqrt x = x ^ (-(1 / 2 : ℝ))
      rw [Real.rpow_neg hx.1, ← Real.sqrt_eq_rpow, one_div]
    _ = 2 * Real.sqrt h := by
      rw [integral_rpow]
      · rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_zero]
        ring
      · left
        norm_num

theorem half_kernel {t h : ℝ} (_ht : 1 ≤ t) (hh : 0 < h) :
    (∫ r in t..t+h, 1 / Real.sqrt (t+h-r)) = 2 * Real.sqrt h := by
  calc
    _ = ∫ x in (t+h) - (t+h)..(t+h) - t, 1 / Real.sqrt x :=
      intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => 1 / Real.sqrt x) (t + h)
    _ = 2 * Real.sqrt h := by
      rw [sub_self, show t + h - t = h by ring]
      exact half_kernel_zero hh

private lemma integral_le_positive_majorant {g k : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hk : 0 < ∫ r in a..b, k r)
    (hle : ∀ r ∈ Ioc a b, g r ≤ k r) :
    (∫ r in a..b, g r) ≤ ∫ r in a..b, k r := by
  rw [intervalIntegral.integral_of_le hab] at hk
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hki : Integrable k (volume.restrict (Ioc a b)) := by
    by_contra h
    exact hk.ne' (MeasureTheory.integral_undef h)
  by_cases hgi : Integrable g (volume.restrict (Ioc a b))
  · apply MeasureTheory.integral_mono_ae hgi hki
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hle r hr
  · rw [MeasureTheory.integral_undef hgi]
    exact hk.le

theorem time_modulus {y f : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hy : ∀ t ≥ 1, t * y t ≤ C) (hf : ∀ t ≥ 1, Real.sqrt t * f t ≤ C)
    (t h : ℝ) (ht : 1 ≤ t) (hh : 0 < h) :
    Real.sqrt h * Real.sqrt (y t) + (∫ r in t..t+h, f r / Real.sqrt (t+h-r)) ≤
      (Real.sqrt C + 2*C) * Real.sqrt (h/t) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hy' : Real.sqrt (y t) ≤ Real.sqrt C / Real.sqrt t := by
    rw [← Real.sqrt_div hc.le]
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ ht0).2
    rw [mul_comm]
    exact hy t ht
  have hker :
      (∫ r in t..t+h, (C / Real.sqrt t) * (1 / Real.sqrt (t+h-r))) =
        C / Real.sqrt t * (2 * Real.sqrt h) := by
    rw [intervalIntegral.integral_const_mul, half_kernel ht hh]
  have hI :
      (∫ r in t..t+h, f r / Real.sqrt (t+h-r)) ≤
        C / Real.sqrt t * (2 * Real.sqrt h) := by
    rw [← hker]
    apply integral_le_positive_majorant (le_add_of_nonneg_right hh.le)
    · rw [hker]
      positivity
    · intro r hr
      have hr0 : 0 < r := lt_trans ht0 hr.1
      have hfr : f r ≤ C / Real.sqrt r := by
        apply (le_div_iff₀ (Real.sqrt_pos.2 hr0)).2
        rw [mul_comm]
        exact hf r (ht.trans hr.1.le)
      have hrt : C / Real.sqrt r ≤ C / Real.sqrt t :=
        div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.2 ht0)
          (Real.sqrt_le_sqrt hr.1.le)
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hfr.trans hrt) (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.sqrt h * (Real.sqrt C / Real.sqrt t) +
          C / Real.sqrt t * (2 * Real.sqrt h) :=
      add_le_add (mul_le_mul_of_nonneg_left hy' (Real.sqrt_nonneg h)) hI
    _ = (Real.sqrt C + 2*C) * Real.sqrt (h/t) := by
      rw [Real.sqrt_div hh.le]
      ring

end ExteriorFlow
