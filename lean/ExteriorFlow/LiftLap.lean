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

/-! # Second derivatives after pulling a vector test back to the original domain -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private theorem liftLap_chain (a b : ℝ) (w : Plane) {f : Field}
    (hf : Differentiable ℝ f) (y v : Plane) :
    fderiv ℝ (fun t => a • f (stretch b w t)) y v =
      a • b • fderiv ℝ f (stretch b w y) v := by
  let A : Plane →L[ℝ] Plane := a • ContinuousLinearMap.id ℝ Plane
  let B : Plane →L[ℝ] Plane := b • ContinuousLinearMap.id ℝ Plane
  have ht : HasFDerivAt (fun t : Plane => t + w)
      (ContinuousLinearMap.id ℝ Plane) y :=
    (ContinuousLinearMap.id ℝ Plane).hasFDerivAt.add_const w
  have hs : HasFDerivAt (stretch b w)
      (B.comp (ContinuousLinearMap.id ℝ Plane)) y :=
    B.hasFDerivAt.comp y ht
  have h := A.hasFDerivAt.comp y
    ((hf (stretch b w y)).hasFDerivAt.comp y hs)
  calc
    _ = a • fderiv ℝ f (stretch b w y) (b • v) :=
      congrArg (fun L : Plane →L[ℝ] Plane => L v) h.fderiv
    _ = _ := by rw [map_smul]

private theorem liftLap_first (r : ℝ) (z : Plane)
    {ψ : Field} (hp : test univ ψ) (j : Fin 2) :
    (fun y => fderiv ℝ (liftedTest r z ψ) y (basis j)) =
      (fun y => (r⁻¹)^2 •
        fderiv ℝ ψ (stretch r⁻¹ (-(r • z)) y) (basis j)) := by
  have hd : Differentiable ℝ ψ := hp.1.differentiable (by simp)
  funext y
  change fderiv ℝ (fun t => r⁻¹ • ψ (stretch r⁻¹ (-(r • z)) t)) y
    (basis j) = _
  rw [liftLap_chain r⁻¹ r⁻¹ (-(r • z)) hd, pow_two, mul_smul]

private theorem liftLap_inverse {r : ℝ} (hr : 0 < r) (z x : Plane) :
    stretch r⁻¹ (-(r • z)) (stretch r z x) = x := by
  unfold stretch
  rw [smul_add r x z, add_assoc, add_neg_cancel, add_zero,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem lift_laplacian {r : ℝ} (hr : 0 < r) (z : Plane)
    {ψ : Field} (hp : test univ ψ) (x : Plane) :
    lapTest (liftedTest r z ψ) (stretch r z x) = (r⁻¹)^3 • lapTest ψ x := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) :=
    hp.1.fderiv_right (by simp)
  unfold lapTest
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  let g : Field := fun y => fderiv ℝ ψ y (basis j)
  have hc : Differentiable ℝ (fun _ : Plane => basis j) := by
    fun_prop
  have hg : Differentiable ℝ g :=
    (hd.differentiable (by simp)).clm_apply hc
  rw [liftLap_first r z hp j]
  change fderiv ℝ
    (fun y => (r⁻¹)^2 • g (stretch r⁻¹ (-(r • z)) y))
    (stretch r z x) (basis j) =
      (r⁻¹)^3 • fderiv ℝ g x (basis j)
  rw [liftLap_chain ((r⁻¹)^2) r⁻¹ (-(r • z)) hg,
    liftLap_inverse hr, ← mul_smul, ← pow_succ]

end ExteriorFlow
