-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Changing physical time to parabolic time in weak identities -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem rescale_weak_interval {s t T : ℝ} (hst : s ≤ t) (hT : 0 < T) {f g : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (T*s) (T*t))
    (he : ∀ r ∈ Icc s t, g r = T * f (T*r)) :
    IntervalIntegrable g volume s t ∧ (∫ r in s..t, g r) = ∫ r in (T*s)..(T*t), f r := by
  have hT0 : T ≠ 0 := hT.ne'
  have hcomp : IntervalIntegrable (fun r => f (T*r)) volume s t := by
    have hscaled : IntervalIntegrable (fun r => f (T*r)) volume
        (T*s/T) (T*t/T) := by
      apply hi.comp_mul_left
    have hs : T*s/T = s := (div_eq_iff hT0).2 (mul_comm T s)
    have ht : T*t/T = t := (div_eq_iff hT0).2 (mul_comm T t)
    rwa [hs, ht] at hscaled
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hcomp ⊢
    unfold IntegrableOn at hcomp ⊢
    refine (hcomp.const_mul T).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (he r ⟨hr.1.le, hr.2⟩).symm
  · calc
      (∫ r in s..t, g r) = ∫ r in s..t, T * f (T*r) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hst] at hr
        exact he r hr
      _ = ∫ r in (T*s)..(T*t), f r := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left]
        all_goals simp [smul_eq_mul,hT0]

end ExteriorFlow
