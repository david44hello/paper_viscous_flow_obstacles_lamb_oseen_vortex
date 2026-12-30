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
public import ExteriorFlow.LiftedTest
public import ExteriorFlow.LiftPair

/-! # Testing the stress after rescaling -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem lift_stress_tensor_smul (r : ℝ) (v : Plane) :
    tensor (r • v) (r • v) = r^2 • tensor v v := by
  ext ij
  change (r * v ij.1) * (r * v ij.2) = r^2 * (v ij.1 * v ij.2)
  ring

private theorem lift_stress_tensor_zero :
    tensor (0 : Plane) 0 = 0 := by
  ext ij
  change (0 : ℝ) * 0 = 0
  exact mul_zero _

theorem lifted_stress_pair {Ω : Region} (ho : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (z : Plane) (u : Field)
    {ψ : Field} (hp : test univ ψ) :
    r^2 * dotIntegral Ω (fun y => tensor (u y) (u y)) (jac (liftedTest r z ψ)) =
      dotIntegral univ (fun x => tensor (zoomField r z (Ω.indicator u) x)
        (zoomField r z (Ω.indicator u) x)) (jac ψ) := by
  let f : Plane → ℝ := fun y =>
    inner ℝ (tensor (u y) (u y)) (jac (liftedTest r z ψ) y)
  have hscale : (∫ y in Ω, f y) =
      r^2 * (∫ x, Ω.indicator f (stretch r z x)) := by
    rw [integral_stretch hr z (Ω.indicator f), integral_indicator ho,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  unfold dotIntegral
  rw [Measure.restrict_univ]
  change r^2 * (∫ y in Ω, f y) = _
  rw [hscale, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : stretch r z x ∈ Ω
  · simp only [zoomField, Set.indicator_of_mem hx, f, lifted_derivative hr z hp x,
      lift_stress_tensor_smul, real_inner_smul_left, inner_smul_right]
    field_simp [hr.ne']
  · simp only [zoomField, Set.indicator_of_notMem hx, smul_zero,
      lift_stress_tensor_zero, inner_zero_left, mul_zero]

end ExteriorFlow
