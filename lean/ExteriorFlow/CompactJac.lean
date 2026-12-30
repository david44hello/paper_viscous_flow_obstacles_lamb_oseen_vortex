-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Classical derivatives give the weak gradient of a smooth compact field -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private lemma compact_of_zero_off {F : Type} [Zero F] {f : Plane → F}
    {s : Set Plane} (hs : IsCompact s) (hz : ∀ x ∉ s, f x = 0) :
    HasCompactSupport f := by
  change IsCompact (closure (Function.support f))
  refine hs.of_isClosed_subset isClosed_closure (closure_minimal ?_ hs.isClosed)
  intro x hx
  by_contra h
  exact hx (hz x h)

private lemma zero_off_tsupport {F : Type} [Zero F] {f : Plane → F}
    {x : Plane} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra h
  exact hx (subset_closure (show x ∈ Function.support f from h))

private lemma fderiv_zero_off_tsupport {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Plane → F} {x : Plane} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have hc : IsClosed (tsupport f) := isClosed_closure
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    exact zero_off_tsupport hy
  rw [he.fderiv_eq]
  simp

private def jacLinear : (Plane →L[ℝ] Plane) →ₗ[ℝ] Matrix2 where
  toFun A := WithLp.toLp 2 (fun ij => A (basis ij.2) ij.1)
  map_add' := by
    intro A B
    rfl
  map_smul' := by
    intro a A
    rfl

private def componentLinear (i : Fin 2) : Plane →L[ℝ] ℝ :=
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        rfl }
  L.toContinuousLinearMap

lemma continuous_jac {u : Field} (hu : ContDiff ℝ ∞ u) :
    Continuous (jac u) := by
  change Continuous (jacLinear ∘ fderiv ℝ u)
  exact jacLinear.continuous_of_finiteDimensional.comp
    (hu.continuous_fderiv (by simp))

lemma compact_jac {u : Field} (hk : HasCompactSupport u) :
    HasCompactSupport (jac u) := by
  refine compact_of_zero_off (s := tsupport u) hk ?_
  intro x hx
  change jacLinear (fderiv ℝ u x) = 0
  rw [fderiv_zero_off_tsupport hx, map_zero]

private lemma component_fderiv {u : Field} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 2) (x : Plane) :
    fderiv ℝ (fun y => u y i) x (basis j) = jac u x (i,j) := by
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have he : fderiv ℝ (fun y => u y i) x =
      (componentLinear i).comp (fderiv ℝ u x) :=
    ((componentLinear i).hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  exact congrArg (fun A : Plane →L[ℝ] ℝ => A (basis j)) he

private lemma compact_integration_by_parts {f g : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (v : Plane) :
    (∫ x, f x * fderiv ℝ g x v) = -(∫ x, fderiv ℝ f x v * g x) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  have hcf : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcg : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmul (a : Plane → ℝ) (ha : Continuous a) :
      Integrable (fun x => a x * g x) := by
    apply (ha.mul hg.continuous).integrable_of_hasCompactSupport
    refine compact_of_zero_off (s := tsupport g) hk ?_
    intro x hx
    change a x * g x = 0
    rw [zero_off_tsupport hx, mul_zero]
  have hfg : Integrable (fun x => f x * g x) :=
    hmul f hf.continuous
  have hf'g : Integrable (fun x => fderiv ℝ f x v * g x) :=
    hmul _ hcf
  have hfg' : Integrable (fun x => f x * fderiv ℝ g x v) := by
    apply (hf.continuous.mul hcg).integrable_of_hasCompactSupport
    refine compact_of_zero_off (s := tsupport g) hk ?_
    intro x hx
    simp [fderiv_zero_off_tsupport hx]
  have hdf' : ∀ x ∈ tsupport g, DifferentiableAt ℝ f x :=
    fun x _ => hdf x
  have hdg' : ∀ x ∈ tsupport f, DifferentiableAt ℝ g x :=
    fun x _ => hdg x
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  all_goals assumption

theorem smooth_weakJac {Ω : Region} {u : Field}
    (hu : ContDiff ℝ ∞ u) (hm : MemLp (jac u) 2 (volume.restrict Ω)) :
    weakJac Ω u (jac u) := by
  refine ⟨hm,?_⟩
  · intro φ hφ i j
    obtain ⟨hsm, hcp, hs⟩ := hφ
    have hleft : (∫ x in Ω, u x i * partialAt j φ x) =
        (∫ x, u x i * partialAt j φ x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport φ := fun h => hx (hs h)
      simp [partialAt, fderiv_zero_off_tsupport hxφ]
    have hright : (∫ x in Ω, jac u x (i,j) * φ x) =
        (∫ x, jac u x (i,j) * φ x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport φ := fun h => hx (hs h)
      rw [zero_off_tsupport hxφ, mul_zero]
    rw [hleft, hright]
    have hcomp : ContDiff ℝ ∞ (fun x => u x i) :=
      (componentLinear i).contDiff.comp hu
    have hibp := compact_integration_by_parts hcomp hsm hcp (basis j)
    simp only [component_fderiv hu i j] at hibp
    exact hibp

theorem compact_weakJac {Ω : Region} {u : Field}
    (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    weakJac Ω u (jac u) := by
  have hfull : MemLp (jac u) 2 (volume : Measure Plane) :=
    (continuous_jac hu).memLp_of_hasCompactSupport (compact_jac hk)
  exact smooth_weakJac hu (hfull.mono_measure Measure.restrict_le_self)

theorem smooth_component_test {u : Field} (hu : ContDiff ℝ ∞ u)
    {φ : Plane → ℝ} (hφ : scalarTest univ φ) (i j : Fin 2) :
    Integrable (fun x => jac u x (i,j) * φ x) volume ∧
    Integrable (fun x => u x i * partialAt j φ x) volume ∧
    (∫ x, u x i * partialAt j φ x) = -(∫ x, jac u x (i,j) * φ x) := by
  have hcomp := (componentLinear i).contDiff.comp hu
  have hc : Continuous (fun x => jac u x (i,j)) :=
    (PiLp.continuous_apply _ _ _).comp (continuous_jac hu)
  have hc' : Continuous (partialAt j φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨?_,?_,?_⟩
  · apply (hc.mul hφ.1.continuous).integrable_of_hasCompactSupport
    refine compact_of_zero_off (s := tsupport φ) hφ.2.1 ?_
    intro x hx
    simp [zero_off_tsupport hx]
  · apply (hcomp.continuous.mul hc').integrable_of_hasCompactSupport
    refine compact_of_zero_off (s := tsupport φ) hφ.2.1 ?_
    intro x hx
    simp [partialAt,fderiv_zero_off_tsupport hx]
  · have he := compact_integration_by_parts hcomp hφ.1 hφ.2.1 (basis j)
    change (∫ x, u x i * partialAt j φ x) =
      -(∫ x, fderiv ℝ (fun y => u y i) x (basis j) * φ x) at he
    simpa only [component_fderiv hu] using he

end ExteriorFlow
