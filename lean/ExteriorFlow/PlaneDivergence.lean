-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.CompactJac
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.VortexBound
public import ExteriorFlow.CutoffPoint

/-! # Solenoidality of the fundamental planar vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private def vortexCoord (i : Fin 2) : Plane →L[ℝ] ℝ :=
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        rfl }
  L.toContinuousLinearMap

private lemma vortexCoord_apply (i : Fin 2) (x : Plane) :
    vortexCoord i x = x i := rfl

private def vortexRotation : Plane →L[ℝ] Plane :=
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := rotate
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [rotate]; ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [rotate] }
  L.toContinuousLinearMap

private lemma vortexRotation_apply (x : Plane) :
    vortexRotation x = rotate x := rfl

private lemma vortex_norm_sq_deriv (x : Plane) :
    HasFDerivAt (fun y : Plane => ‖y‖ ^ 2)
      ((x 0 • vortexCoord 0 + x 0 • vortexCoord 0) +
       (x 1 • vortexCoord 1 + x 1 • vortexCoord 1)) x := by
  have heq : (fun y : Plane => ‖y‖ ^ 2) =
      (fun y : Plane => y 0 * y 0 + y 1 * y 1) := by
    funext y
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs, ← pow_two]
  have h0 : HasFDerivAt (fun y : Plane => y 0) (vortexCoord 0) x :=
    (vortexCoord 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) (vortexCoord 1) x :=
    (vortexCoord 1).hasFDerivAt
  rw [heq]
  exact (h0.mul h0).add (h1.mul h1)

private lemma vortex_diagonal_sum {t : ℝ} (_ht : 0 < t)
    {x : Plane} (hx : x ≠ 0) :
    jac (oseen t) x (0,0) + jac (oseen t) x (1,1) = 0 := by
  let a : ℝ → ℝ := fun q =>
    (1 - Real.exp (-q / (4 * t))) / (2 * Real.pi * q)
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha : DifferentiableAt ℝ a (‖x‖ ^ 2) := by
    unfold a
    fun_prop (disch := positivity)
  have hr : HasFDerivAt rotate vortexRotation x :=
    vortexRotation.hasFDerivAt
  have hd :=
    (ha.hasDerivAt.hasFDerivAt.comp x (vortex_norm_sq_deriv x)).smul hr
  change HasFDerivAt (𝕜 := ℝ) (oseen t) _ x at hd
  change fderiv ℝ (oseen t) x (basis 0) 0 +
    fderiv ℝ (oseen t) x (basis 1) 1 = 0
  rw [hd.fderiv]
  simp [vortexCoord_apply, vortexRotation_apply, basis,
    EuclideanSpace.single, rotate,
    ContinuousLinearMap.smulRight_apply]; ring

theorem oseen_solenoidal {t : ℝ} (ht : 0 < t) : solenoidal univ (oseen t) := by
  intro φ hφ
  have h0 := smooth_component_test (smooth_oseen t ht) hφ 0 0
  have h1 := smooth_component_test (smooth_oseen t ht) hφ 1 1
  have hne : ∀ᵐ x ∂(volume : Measure Plane), x ≠ 0 := by
    simp [ae_iff]
  have hsum :
      (fun x => jac (oseen t) x (0,0) * φ x +
        jac (oseen t) x (1,1) * φ x) =ᵐ[volume]
        (fun _ => (0 : ℝ)) := by
    filter_upwards [hne] with x hx
    rw [← add_mul, vortex_diagonal_sum ht hx, zero_mul]
  have hi := integral_congr_ae hsum
  rw [integral_add h0.1 h1.1, integral_zero] at hi
  simp only [Measure.restrict_univ, Fin.sum_univ_two]
  rw [integral_add h0.2.1 h1.2.1, h0.2.2, h1.2.2]
  linarith only [hi]

end ExteriorFlow
