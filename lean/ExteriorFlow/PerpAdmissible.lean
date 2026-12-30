-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.NoSlip
public import ExteriorFlow.CurlTrace
public import ExteriorFlow.PerpSolenoidal

/-! # Compact divergence-free tests from compact scalar functions -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ExteriorFlow

private def perpLinear : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  let L : (Plane →L[ℝ] ℝ) →ₗ[ℝ] Plane :=
    { toFun := fun A => !₂[-A (basis 1), A (basis 0)]
      map_add' := by
        intro A B
        ext i
        fin_cases i
        · change -(A (basis 1) + B (basis 1)) =
            -A (basis 1) + -B (basis 1)
          ring
        · rfl
      map_smul' := by
        intro c A
        ext i
        fin_cases i
        · change -(c * A (basis 1)) = c * (-A (basis 1))
          ring
        · rfl }
  L.toContinuousLinearMap

private theorem perpLinear_compact {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) :
    HasCompactSupport (perpLinear ∘ fderiv ℝ φ) := by
  change IsCompact (closure (Function.support φ)) at hc
  change IsCompact (closure (Function.support (perpLinear ∘ fderiv ℝ φ)))
  refine hc.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closure)
  intro x hx
  by_contra h
  have ho : (closure (Function.support φ))ᶜ ∈ 𝓝 x :=
    isClosed_closure.isOpen_compl.mem_nhds h
  have hz : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [ho] with y hy
    by_contra hne
    exact hy (subset_closure (show y ∈ Function.support φ from hne))
  have hd : fderiv ℝ φ x = 0 := by
    rw [hz.fderiv_eq]
    simp
  change perpLinear (fderiv ℝ φ x) ≠ 0 at hx
  exact hx (by rw [hd, map_zero])

private theorem perpLinear_divergence {φ : Plane → ℝ}
    (hf : ContDiff ℝ ∞ φ)
    (hD : ContDiff ℝ ∞ (fderiv ℝ φ)) (x : Plane) :
    ∑ i, jac (perpLinear ∘ fderiv ℝ φ) x (i,i) = 0 := by
  have hd : HasFDerivAt (perpLinear ∘ fderiv ℝ φ)
      (perpLinear.comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    perpLinear.hasFDerivAt.comp x
      ((hD.differentiable (by simp)) x).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ φ x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [Fin.sum_univ_two]
  unfold jac
  rw [hd.fderiv]
  change -(fderiv ℝ (fderiv ℝ φ) x (basis 0) (basis 1)) +
    fderiv ℝ (fderiv ℝ φ) x (basis 1) (basis 0) = 0
  rw [hs (basis 0) (basis 1), neg_add_cancel]

theorem test_perp {φ : Plane → ℝ} (h : scalarTest univ φ) :
    test univ (perpTest φ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) :=
    h.1.fderiv_right (by simp)
  have heq : perpTest φ = perpLinear ∘ fderiv ℝ φ := rfl
  rw [heq]
  exact ⟨perpLinear.contDiff.comp hD, perpLinear_compact h.2.1,
    subset_univ _, perpLinear_divergence h.1 hD⟩

end ExteriorFlow
