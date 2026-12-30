-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Plane

/-! # Mean bounds for the two-dimensional Biot–Savart kernel -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

open Metric

theorem ball_area (x : Plane) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball x R) = R^2 * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le]

private def shortPart (R : ℝ) (x : Plane) : ℝ :=
  (Iio R).indicator (fun r : ℝ => r⁻¹) ‖x‖

private theorem shortPart_mass {R : ℝ} (hR : 0 < R) :
    (∫ x : Plane, shortPart R x) = 2 * Real.pi * R := by
  unfold shortPart
  rw [integral_fun_norm_addHaar (volume : Measure Plane)
    ((Iio R).indicator (fun r : ℝ => r⁻¹))]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim, ball_area 0 zero_le_one]
  have he : (∫ y in Ioi (0:ℝ), y^(2-1 : ℕ) •
      ((Iio R).indicator (fun r : ℝ => r⁻¹)) y) = R := by
    calc
      _ = ∫ y in Ioi (0:ℝ), (Iio R).indicator (fun _ => (1:ℝ)) y := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        have hy' : 0 < y := hy
        by_cases h : y < R
        · simp [indicator_of_mem (show y ∈ Iio R from h), hy'.ne']
        · simp [indicator_of_notMem (show y ∉ Iio R from h)]
      _ = R := by
        rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio, setIntegral_const]
        simp [Real.volume_real_Ioo_of_le hR.le]
  rw [he, nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

private theorem shortPart_integrable {R : ℝ} (hR : 0 < R) : Integrable (shortPart R) volume := by
  by_contra h
  exact (by positivity : 0 < 2 * Real.pi * R).ne'
    ((shortPart_mass hR).symm.trans (integral_undef h))

private theorem shortPart_nonneg (R : ℝ) (x : Plane) : 0 ≤ shortPart R x := by
  unfold shortPart
  by_cases h : ‖x‖ ∈ Iio R
  · rw [indicator_of_mem h]; positivity
  · rw [indicator_of_notMem h]

/-- An arbitrary ball of radius R need not be centered at the singularity. -/
theorem inverse_radius_integral (x y : Plane) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z => ‖z-y‖⁻¹) (ball x R) volume ∧
    (∫ z in ball x R, ‖z-y‖⁻¹) ≤ 3 * Real.pi * R := by
  let f := fun z => shortPart R (z-y)
  have hi : Integrable f volume := by
    simpa only [f, sub_eq_add_neg] using (shortPart_integrable hR).comp_add_right (-y)
  have hfull : (∫ z, f z) = 2 * Real.pi * R := by
    simp only [f,sub_eq_add_neg,integral_add_right_eq_self,shortPart_mass hR]
  have hpart := setIntegral_le_integral (s := ball x R) hi
    (Eventually.of_forall (fun z => shortPart_nonneg R (z-y)))
  have hfin : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : IntegrableOn (fun _ : Plane => R⁻¹) (ball x R) volume :=
    integrableOn_const hfin
  have hmajor (z : Plane) : ‖z-y‖⁻¹ ≤ f z + R⁻¹ := by
    by_cases h : ‖z-y‖ < R
    · simp only [f,shortPart, indicator_of_mem (show ‖z-y‖ ∈ Iio R from h)]
      exact le_add_of_nonneg_right (by positivity)
    · apply le_trans _ (le_add_of_nonneg_left (shortPart_nonneg R (z-y)))
      simpa only [one_div] using one_div_le_one_div_of_le hR (le_of_not_gt h)
  have hlow : IntegrableOn (fun z => ‖z-y‖⁻¹) (ball x R) volume := by
    apply (hi.integrableOn.add hc).mono' (by fun_prop)
    filter_upwards with z
    simpa only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖z-y‖⁻¹)] using hmajor z
  refine ⟨hlow,?_⟩
  apply (integral_mono hlow (hi.integrableOn.add hc) hmajor).trans
  simp only [Pi.add_apply]
  rw [integral_add hi.integrableOn hc, setIntegral_const, ball_area x hR.le, smul_eq_mul]
  have he : R^2 * Real.pi * R⁻¹ = Real.pi * R := by field_simp
  rw [he]
  linarith

end ExteriorFlow
