-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Convolution

/-! # Local integrability of an Abel convolution from L1 and positive-time continuity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma abel_root_integrable {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt x)⁻¹) volume 0 u := by
  have hp : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 u := by
    apply intervalIntegral.intervalIntegrable_rpow'
    norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
  refine hp.1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le]

private lemma abel_reflected_integrable {m t : ℝ} (hmt : m < t) :
    IntervalIntegrable (fun r : ℝ => (Real.sqrt (t - r))⁻¹) volume m t := by
  have hk := (abel_root_integrable (sub_pos.mpr hmt)).comp_sub_left t
  simp only [sub_zero, sub_sub_cancel] at hk
  exact hk.symm

theorem integrable_abel {f : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hi : IntervalIntegrable f volume s t) (hc : ContinuousOn f (Ioi 0)) :
    IntervalIntegrable (fun r => f r / Real.sqrt (t-r)) volume s t := by
  let m := (s + t) / 2
  have hsm : s < m := by
    dsimp [m]
    linarith
  have hmt : m < t := by
    dsimp [m]
    linarith
  have hm : 0 < m := hs.trans_lt hsm
  have hleft : IntervalIntegrable f volume s m := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsm.le]
    exact hi.1.mono_set (Ioc_subset_Ioc le_rfl hmt.le)
  have hkernel : ContinuousOn (fun r : ℝ => (Real.sqrt (t - r))⁻¹) (uIcc s m) := by
    rw [uIcc_of_le hsm.le]
    have hcont : Continuous (fun r : ℝ => Real.sqrt (t - r)) :=
      Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
    refine hcont.continuousOn.inv₀ ?_
    intro r hr
    exact (Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_lt hr.2 hmt))).ne'
  have hright : ContinuousOn f (uIcc m t) := by
    rw [uIcc_of_le hmt.le]
    exact hc.mono fun r hr => lt_of_lt_of_le hm hr.1
  simp only [div_eq_mul_inv]
  refine (hleft.mul_continuousOn hkernel).trans ?_
  simpa only [mul_comm] using
    (abel_reflected_integrable hmt).mul_continuousOn hright

end ExteriorFlow
