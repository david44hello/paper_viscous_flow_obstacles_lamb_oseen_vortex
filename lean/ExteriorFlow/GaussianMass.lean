-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane

/-! # Normalization of the two-dimensional Gaussian -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem gaussian_mass (t : ℝ) (ht : 0 < t) :
    Integrable (gaussian t) volume ∧ (∫ x, gaussian t x) = 1 := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have hdim : Module.finrank ℝ Plane = 2 := by
    simp [Plane]
  have hpow : (Module.finrank ℝ Plane : ℝ) / 2 = 1 := by
    rw [hdim]
    norm_num
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) hb
  rw [hpow, Real.rpow_one] at hg
  have hf : gaussian t = fun x : Plane =>
      (1 / (4 * Real.pi * t)) * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
    funext x
    have harg : -‖x‖ ^ 2 / (4 * t) = -(1 / (4 * t)) * ‖x‖ ^ 2 := by
      ring
    rw [gaussian, harg]
    ring
  have hpi : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by
    rw [div_eq_mul_inv, one_div, inv_inv]
    ring
  have hmass : (∫ x, gaussian t x) = 1 := by
    rw [hf, integral_const_mul, hg, hpi, one_div]
    exact inv_mul_cancel₀ (by positivity)
  refine ⟨?_, hmass⟩
  by_contra h
  rw [integral_undef h] at hmass
  exact zero_ne_one hmass

end ExteriorFlow
