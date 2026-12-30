-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.SmoothVortex

/-! # Joint smoothness of the time-shifted cutoff vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private def timeRotateLinear : Plane →ₗ[ℝ] Plane where
  toFun := rotate
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [rotate]; ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [rotate]

private theorem time_smooth_rotate : ContDiff ℝ ∞ rotate := by
  exact timeRotateLinear.toContinuousLinearMap.contDiff

theorem smooth_background {Ω : Region} {χ : Plane → ℝ} (hc : Cutoff Ω χ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => truncated χ p.1 p.2)
      {p | -1 < p.1} := by
  intro p hp
  change -1 < p.1 at hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : p.2 = 0
  · obtain ⟨R, hR, _, hzero, _⟩ := hc.radii
    have hpR : ‖p.2‖ < R := by
      rw [hx, norm_zero]
      exact lt_of_lt_of_le zero_lt_one hR
    have hcont : ContinuousAt (fun q : ℝ × Plane => ‖q.2‖) p :=
      continuous_snd.norm.continuousAt
    have hsmall : ∀ᶠ q in 𝓝 p, ‖q.2‖ < R :=
      hcont.eventually (Iio_mem_nhds hpR)
    have hz : ContDiffAt ℝ ∞ (fun _ : ℝ × Plane => (0 : Plane)) p :=
      contDiff_const.contDiffAt
    apply hz.congr_of_eventuallyEq
    filter_upwards [hsmall] with q hq
    simp [truncated, hzero q.2 hq.le]
  · have hsnd : ContDiff ℝ ∞ (fun q : ℝ × Plane => q.2) :=
      contDiff_snd
    have hsq : ContDiff ℝ ∞ (fun q : ℝ × Plane => ‖q.2‖ ^ 2) := by
      simp only [← real_inner_self_eq_norm_sq]
      exact hsnd.inner ℝ hsnd
    have htime : ContDiff ℝ ∞ (fun q : ℝ × Plane => 4 * (1 + q.1)) :=
      contDiff_const.mul (contDiff_const.add contDiff_fst)
    have ht : 4 * (1 + p.1) ≠ 0 := by
      linarith
    have harg : ContDiffAt ℝ ∞
        (fun q : ℝ × Plane => -‖q.2‖^2 / (4 * (1 + q.1))) p :=
      hsq.neg.contDiffAt.div htime.contDiffAt ht
    have he : ContDiffAt ℝ ∞
        (fun q : ℝ × Plane => Real.exp (-‖q.2‖^2 / (4 * (1 + q.1)))) p :=
      Real.contDiff_exp.contDiffAt.comp p harg
    have hone : ContDiffAt ℝ ∞ (fun _ : ℝ × Plane => (1 : ℝ)) p :=
      contDiff_const.contDiffAt
    have hden : ContDiff ℝ ∞
        (fun q : ℝ × Plane => 2 * Real.pi * ‖q.2‖^2) :=
      contDiff_const.mul hsq
    have hne : 2 * Real.pi * ‖p.2‖^2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    have hcoeff := (hone.sub he).div hden.contDiffAt hne
    have hrot : ContDiff ℝ ∞ (fun q : ℝ × Plane => rotate q.2) :=
      time_smooth_rotate.comp hsnd
    have hcut : ContDiff ℝ ∞ (fun q : ℝ × Plane => χ q.2) :=
      hc.smooth.comp hsnd
    exact hcut.contDiffAt.smul (hcoeff.smul hrot.contDiffAt)

end ExteriorFlow
