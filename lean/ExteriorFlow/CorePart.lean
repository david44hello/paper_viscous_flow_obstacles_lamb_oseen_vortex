-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.HeatPowers

/-! # Heat integral on a subinterval is bounded by its full value -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem core_integral_sub {s t a b : ℝ} (hs : 0 < s) (ht : s < t)
    (ha : -1 < a) (hb : -1 < b) :
    (∫ r in s..t, (t-r)^a * r^b) ≤ coreIntegral a b t := by
  have h := core_integrable ha hb (hs.trans ht)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans ht).le] at h
  have h₁ : IntervalIntegrable (fun r => (t-r)^a * r^b) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    exact h.mono_set (Ioc_subset_Ioc le_rfl ht.le)
  have h₂ : IntervalIntegrable (fun r => (t-r)^a * r^b) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact h.mono_set (Ioc_subset_Ioc hs.le le_rfl)
  unfold coreIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  apply le_add_of_nonneg_left
  apply intervalIntegral.integral_nonneg hs.le
  intro r hr
  exact mul_nonneg
    (Real.rpow_nonneg (sub_nonneg.mpr (hr.2.trans ht.le)) _)
    (Real.rpow_nonneg hr.1 _)

open intervalIntegral in
theorem kernel_integral {s t a : ℝ} (_ht : s < t) (ha : -1 < a) :
    (∫ r in s..t, (t-r)^a) = (t-s)^(a+1) / (a+1) := by
  calc
    (∫ r in s..t, (t-r)^a) = ∫ r in t-t..t-s, r^a :=
      integral_comp_sub_left (fun r : ℝ => r^a) t
    _ = (t-s)^(a+1) / (a+1) := by
      rw [sub_self, integral_rpow (Or.inl ha),
        Real.zero_rpow (show a + 1 ≠ 0 by linarith), sub_zero]

end ExteriorFlow
