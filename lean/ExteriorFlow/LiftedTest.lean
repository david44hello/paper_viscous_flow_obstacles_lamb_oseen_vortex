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

/-! # Dilation of divergence free test functions -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private theorem lifted_stretch_smooth (r : ℝ) (z : Plane) :
    ContDiff ℝ ∞ (stretch r z) := by
  unfold stretch
  fun_prop

private theorem lifted_stretch_inverse {r : ℝ} (hr : 0 < r) (z x : Plane) :
    stretch r z (stretch r⁻¹ (-(r • z)) x) = x := by
  unfold stretch
  rw [smul_add r _ z, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
    add_assoc, neg_add_cancel, add_zero]

theorem lifted_derivative {r : ℝ} (hr : 0 < r) (z : Plane)
    {ψ : Field} (hp : test univ ψ) (x : Plane) :
    jac (liftedTest r z ψ) (stretch r z x) = r⁻¹ • r⁻¹ • jac ψ x := by
  let L : Plane →L[ℝ] Plane := r⁻¹ • ContinuousLinearMap.id ℝ Plane
  let g : Field := stretch r⁻¹ (-(r • z))
  have hinv : g (stretch r z x) = x := by
    change r⁻¹ • (r • (x + z) + -(r • z)) = x
    rw [smul_add r x z, add_assoc, add_neg_cancel, add_zero,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hg : HasFDerivAt g L (stretch r z x) := by
    have he : g = fun y : Plane => L y + L (-(r • z)) := by
      funext y
      exact map_add L y (-(r • z))
    rw [he]
    exact L.hasFDerivAt.add_const _
  have hψ : Differentiable ℝ ψ := hp.1.differentiable (by simp)
  have hcomp : HasFDerivAt (liftedTest r z ψ)
      (L.comp ((fderiv ℝ ψ (g (stretch r z x))).comp L)) (stretch r z x) := by
    exact L.hasFDerivAt.comp (stretch r z x)
      ((hψ (g (stretch r z x))).hasFDerivAt.comp (stretch r z x) hg)
  have hD : fderiv ℝ (liftedTest r z ψ) (stretch r z x) =
      r⁻¹ • r⁻¹ • fderiv ℝ ψ x := by
    rw [hcomp.fderiv, hinv]
    apply ContinuousLinearMap.ext
    intro v
    change r⁻¹ • fderiv ℝ ψ x (r⁻¹ • v) =
      r⁻¹ • r⁻¹ • fderiv ℝ ψ x v
    rw [map_smul]
  unfold jac
  rw [hD]; rfl

theorem lifted_support {r : ℝ} (hr : 0 < r) (z : Plane)
    {Ω : Region} {ψ : Field} (hp : test univ ψ)
    (hsub : ∀ x ∈ tsupport ψ, stretch r z x ∈ Ω) :
    test Ω (liftedTest r z ψ) := by
  have hc : IsCompact (tsupport ψ) := hp.2.1
  have hk : IsCompact (stretch r z '' tsupport ψ) :=
    hc.image (lifted_stretch_smooth r z).continuous
  have hts : tsupport (liftedTest r z ψ) ⊆ stretch r z '' tsupport ψ := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    refine ⟨stretch r⁻¹ (-(r • z)) x, ?_, lifted_stretch_inverse hr z x⟩
    refine subset_closure ?_
    change ψ (stretch r⁻¹ (-(r • z)) x) ≠ 0
    intro hz
    change r⁻¹ • ψ (stretch r⁻¹ (-(r • z)) x) ≠ 0 at hx
    exact hx (by rw [hz, smul_zero])
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞
      (fun x : Plane => r⁻¹ • ψ (stretch r⁻¹ (-(r • z)) x))
    have hconst : ContDiff ℝ ∞ (fun _ : Plane => (r⁻¹ : ℝ)) :=
      contDiff_const
    exact hconst.smul
      (hp.1.comp (lifted_stretch_smooth r⁻¹ (-(r • z))))
  · change IsCompact (tsupport (liftedTest r z ψ))
    exact hk.of_isClosed_subset (isClosed_tsupport _) hts
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hts hx
    exact hsub y hy
  · intro x
    obtain ⟨y, rfl⟩ : ∃ y, stretch r z y = x :=
      ⟨stretch r⁻¹ (-(r • z)) x, lifted_stretch_inverse hr z x⟩
    rw [lifted_derivative hr z hp y]
    change (∑ i, r⁻¹ * (r⁻¹ * jac ψ y (i,i))) = 0
    rw [← Finset.mul_sum, ← Finset.mul_sum, hp.2.2.2 y, mul_zero, mul_zero]

end ExteriorFlow
