-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds
public import ExteriorFlow.BallAveraging
public import ExteriorFlow.Scaling
public import ExteriorFlow.ChangeVariables
public import ExteriorFlow.TransportGradient
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FormSub
public import ExteriorFlow.CompactJac
public import ExteriorFlow.TestForm
public import ExteriorFlow.FixedTests

/-! # The exact parabolic rescaling of a time-shifted vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma vortex_indicator {Ω : Region} {χ : Plane → ℝ} (hχ : Cutoff Ω χ)
    (s : ℝ) (y : Plane) :
    Ω.indicator (truncated χ s) y = χ y • theta s y := by
  by_cases hy : y ∈ Ω
  · exact Set.indicator_of_mem hy (truncated χ s)
  · obtain ⟨R, _, hR, hzero, _⟩ := hχ.radii
    have hball : y ∈ Metric.ball (0 : Plane) R :=
      hR (show y ∈ Ωᶜ from hy)
    rw [Metric.mem_ball, dist_zero_right] at hball
    simp [Set.indicator, hy, hzero y hball.le]

private lemma vortex_rotate_smul (r : ℝ) (y : Plane) :
    rotate (r • y) = r • rotate y := by
  ext i
  fin_cases i
  · change -(r * y 1) = r * (-(y 1))
    exact (mul_neg r (y 1)).symm
  · rfl

private lemma vortex_scalar {T : ℝ} (hT : 0 < T) (a u : ℝ) :
    Real.sqrt T * (a / (2 * Real.pi * (T * u))) * Real.sqrt T =
      a / (2 * Real.pi * u) := by
  calc
    _ = (Real.sqrt T)^2 * a / (T * (2 * Real.pi * u)) := by
      rw [mul_left_comm (2 * Real.pi) T u]
      ring
    _ = _ := by
      rw [Real.sq_sqrt hT.le, mul_div_mul_left _ _ hT.ne']

private lemma vortex_theta_scale {T : ℝ} (hT : 0 < T) (t : ℝ) (y : Plane) :
    Real.sqrt T • theta (T*t) (Real.sqrt T • y) =
      oseen (t + T⁻¹) y := by
  have hnorm : ‖Real.sqrt T • y‖^2 = T * ‖y‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg T),
      mul_pow, Real.sq_sqrt hT.le]
  have htime : 4 * (1 + T*t) = T * (4 * (t + T⁻¹)) := by
    calc
      4 * (1 + T*t) = 4 * (T * T⁻¹ + T*t) := by
        rw [mul_inv_cancel₀ hT.ne']
      _ = T * (4 * (t + T⁻¹)) := by ring
  have hexp : -(T * ‖y‖^2) / (4 * (1 + T*t)) =
      -‖y‖^2 / (4 * (t + T⁻¹)) := by
    rw [htime, ← mul_neg, mul_div_mul_left _ _ hT.ne']
  unfold theta oseen
  rw [hnorm, hexp, vortex_rotate_smul, smul_smul, smul_smul,
    vortex_scalar hT]

theorem vortex_zoom {Ω : Region} {χ : Plane → ℝ} (hχ : Cutoff Ω χ)
    {T : ℝ} (hT : 0 < T) (z x : Plane) (t : ℝ) (_ht : 0 < t) :
    zoomField (Real.sqrt T) z (Ω.indicator (truncated χ (T*t))) x =
      χ (stretch (Real.sqrt T) z x) • oseen (t + T⁻¹) (x+z) := by
  rw [zoomField, vortex_indicator hχ,
    smul_comm (Real.sqrt T) (χ (stretch (Real.sqrt T) z x)),
    stretch, vortex_theta_scale hT]

end ExteriorFlow
