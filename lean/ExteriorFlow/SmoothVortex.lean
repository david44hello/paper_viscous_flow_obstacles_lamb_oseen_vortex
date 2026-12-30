-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # The removable center of the Lamb–Oseen field -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private def rotateLinear : Plane →ₗ[ℝ] Plane where
  toFun := rotate
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [rotate]; ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [rotate]

private theorem smooth_rotate : ContDiff ℝ ∞ rotate := by
  exact rotateLinear.toContinuousLinearMap.contDiff

private theorem oseen_eq_dslope (t : ℝ) (ht : 0 < t) :
    oseen t = fun x : Plane =>
      (dslope Real.exp 0 (-‖x‖^2 / (4*t)) / (8*Real.pi*t)) • rotate x := by
  funext x
  by_cases hx : x = 0
  · subst x
    have hzero : rotate (0 : Plane) = 0 := map_zero rotateLinear
    simp only [oseen, hzero, smul_zero]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hu : -‖x‖^2 / (4*t) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hn))
        (mul_ne_zero (by norm_num) ht.ne')
    unfold oseen
    rw [dslope_of_ne, slope_def_field, Real.exp_zero, sub_zero]
    · congr 1
      field_simp [hn, ht.ne', Real.pi_ne_zero]; ring
    · exact hu

private theorem smooth_exp_dslope :
    ContDiff ℝ ∞ (dslope Real.exp 0) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  apply AnalyticAt.contDiffAt
  rw [analyticAt_dslope]
  apply analyticAt_rexp

theorem smooth_oseen (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (oseen t) := by
  rw [oseen_eq_dslope t ht]
  have hn : ContDiff ℝ ∞ (fun x : Plane => ‖x‖^2) := by
    exact contDiff_norm_sq ℝ
  have harg : ContDiff ℝ ∞ (fun x : Plane => -‖x‖^2 / (4*t)) := by
    simp only [div_eq_mul_inv]
    exact hn.neg.mul contDiff_const
  have hc : ContDiff ℝ ∞ (fun x : Plane =>
      dslope Real.exp 0 (-‖x‖^2 / (4*t)) / (8*Real.pi*t)) := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (smooth_exp_dslope.comp harg).mul
        (show ContDiff ℝ ∞ (fun _ : Plane => (8*Real.pi*t)⁻¹) from contDiff_const)
  exact hc.smul smooth_rotate

theorem smooth_cutoff_difference {Ω : Region} {χ : Plane → ℝ}
    (hχ : Cutoff Ω χ) (t : ℝ) (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (truncated χ t - theta t) ∧ HasCompactSupport (truncated χ t - theta t) := by
  have hθ : ContDiff ℝ ∞ (theta t) :=
    smooth_oseen (1+t) (by linarith)
  refine ⟨(hχ.smooth.smul hθ).sub hθ, ?_⟩
  obtain ⟨R, _, _, _, houter⟩ := hχ.radii
  have hball := isCompact_closedBall (0 : Plane) (2*R)
  change IsCompact (closure (Function.support (truncated χ t - theta t)))
  refine hball.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hball.isClosed
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  change (truncated χ t - theta t) x ≠ 0 at hx
  exact hx (by simp [truncated, houter x h.le])

end ExteriorFlow
