-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Heat-kernel scaling for the whole-plane vorticity bootstrap -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem scale_beta {a b t : ℝ} (ht : 0 < t) :
    (∫ r in (0:ℝ)..t, (t-r)^a * r^b) =
      t^(a+b+1) * (∫ u in (0:ℝ)..1, (1-u)^a * u^b) := by
  let f : ℝ → ℝ := fun r => (t-r)^a * r^b
  have hscale : (∫ u in (0:ℝ)..1, f (t*u)) =
      t⁻¹ * (∫ r in (0:ℝ)..t, f r) := by
    rw [intervalIntegral.integral_comp_mul_left] <;>
      simp [ht.ne', smul_eq_mul]
  have hfactor : (∫ u in (0:ℝ)..1, f (t*u)) =
      ∫ u in (0:ℝ)..1, t^(a+b) * ((1-u)^a * u^b) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change (t - t*u)^a * (t*u)^b = t^(a+b) * ((1-u)^a * u^b)
    rw [show t - t*u = t*(1-u) by ring,
      Real.mul_rpow ht.le (sub_nonneg.mpr hu.2),
      Real.mul_rpow ht.le hu.1, Real.rpow_add ht]
    ring
  rw [intervalIntegral.integral_const_mul] at hfactor
  have hp : t^(a+b+1) = t^(a+b) * t := by
    rw [Real.rpow_add ht, Real.rpow_one]
  calc
    _ = t * (∫ u in (0:ℝ)..1, f (t*u)) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    _ = _ := by
      rw [hfactor, hp]
      ring

open intervalIntegral in
theorem beta_finite {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun u : ℝ => (1-u)^a * u^b) volume 0 1 := by
  have hpow {s : ℝ} (hs : -1 < s) (x y : ℝ) :
      IntervalIntegrable (fun u : ℝ => u^s) volume x y := by
    apply intervalIntegrable_rpow'
    exact hs
  have hca : ContinuousOn (fun u : ℝ => (1-u)^a)
      (uIcc (0:ℝ) (1/2)) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    intro u hu
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.rpow_const
    · fun_prop
    · left
      linarith [hu.2]
  have hcb : ContinuousOn (fun u : ℝ => u^b)
      (uIcc (1/2:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
    intro u hu
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.rpow_const
    · fun_prop
    · left
      linarith [hu.1]
  have hleft : IntervalIntegrable (fun u : ℝ => (1-u)^a * u^b)
      volume 0 (1/2) := by
    have h : IntervalIntegrable (fun u : ℝ => u^b * (1-u)^a)
        volume 0 (1/2) :=
      (hpow hb 0 (1/2)).mul_continuousOn hca
    simpa only [mul_comm] using h
  have hreflect : IntervalIntegrable (fun u : ℝ => (1-u)^a)
      volume (1/2) 1 := by
    have h := (hpow ha (1/2) 0).comp_sub_left 1
    norm_num at h
    exact h
  have hright : IntervalIntegrable (fun u : ℝ => (1-u)^a * u^b)
      volume (1/2) 1 :=
    hreflect.mul_continuousOn hcb
  exact hleft.trans hright

end ExteriorFlow
