-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds
public import ExteriorFlow.BiotBounds
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.VortexBound
public import ExteriorFlow.PlaneVortex
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits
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

/-! # Uniform positive-time scaling of the Oseen gradient -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem gradient_oseen_dilate {a : ℝ} (ha : 0 < a) (x : Plane) :
    oseen (a ^ 2) (a • x) = a⁻¹ • oseen 1 x := by
  by_cases hx : x = 0
  · simp [hx, oseen]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hrot : rotate (a • x) = a • rotate x := by
    ext i
    fin_cases i <;> simp [rotate]
  have hn : ‖a • x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  have he : -(a ^ 2 * ‖x‖ ^ 2) / (4 * a ^ 2) =
      -‖x‖ ^ 2 / (4 * 1) := by
    field_simp [ha.ne']
  unfold oseen
  rw [hrot, hn, he, smul_smul, smul_smul]
  congr 1
  field_simp [ha.ne', hx', Real.pi_ne_zero]

private theorem gradient_oseen_zoom {t : ℝ} (ht : 0 < t) :
    oseen t = zoomField (Real.sqrt t)⁻¹ 0 (oseen 1) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  funext x
  have h := gradient_oseen_dilate hs ((Real.sqrt t)⁻¹ • x)
  rw [Real.sq_sqrt ht.le, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h
  simpa only [zoomField, stretch, add_zero] using h

private theorem gradient_jac_zoom_zero (r : ℝ) {f : Field}
    (hf : Differentiable ℝ f) :
    jac (zoomField r 0 f) = r • zoomField r 0 (jac f) := by
  let L : Plane →L[ℝ] Plane := r • ContinuousLinearMap.id ℝ Plane
  have hL (y : Plane) : HasFDerivAt L L y := by
    apply L.hasFDerivAt
  have he : zoomField r 0 f = L ∘ f ∘ L := by
    funext y
    change r • f (r • (y + 0)) = r • f (r • y)
    rw [add_zero]
  rw [he]
  funext x
  have hd : fderiv ℝ (L ∘ f ∘ L) x =
      r • r • fderiv ℝ f (r • x) := by
    have hc := (hL (f (L x))).comp x
      ((hf (L x)).hasFDerivAt.comp x (hL x))
    rw [hc.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change r • (fderiv ℝ f (r • x) (r • v)) =
      r • r • (fderiv ℝ f (r • x) v)
    rw [map_smul]
  change jac (L ∘ f ∘ L) x = r • r • jac f (r • (x + 0))
  rw [add_zero]
  unfold jac
  rw [hd]; rfl

theorem fundamental_gradient_scale (hm : MemLp (jac (oseen 1)) 2 volume)
    {t : ℝ} (ht : 0 < t) :
    MemLp (jac (oseen t)) 2 volume ∧
    size univ 2 (jac (oseen t)) = (Real.sqrt t)⁻¹ * size univ 2 (jac (oseen 1)) := by
  have hr : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hs := smooth_oseen 1 one_pos
  have hd : Differentiable ℝ (oseen 1) := hs.differentiable (by simp)
  have hw : weakJac univ (oseen 1) (jac (oseen 1)) := by
    apply smooth_weakJac hs
    simpa only [Measure.restrict_univ] using hm
  rw [gradient_oseen_zoom ht, gradient_jac_zoom_zero _ hd]
  constructor
  · simpa only [Measure.restrict_univ] using (zoom_jac hr (0 : Plane) hw).1
  · rw [← (stretch_l2 hr (0 : Plane) hm).2]
    unfold size
    rw [lpNorm_const_smul]
    congr 1
    change ‖(Real.sqrt t)⁻¹‖ = (Real.sqrt t)⁻¹
    rw [Real.norm_eq_abs, abs_of_pos hr]

end ExteriorFlow
