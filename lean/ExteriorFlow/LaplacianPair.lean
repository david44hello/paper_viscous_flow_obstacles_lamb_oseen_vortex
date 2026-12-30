-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.CompactJac

/-! # Spatial integration by parts for the background heat equation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private def lapPairComponent (i : Fin 2) : Plane →L[ℝ] ℝ :=
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        rfl }
  L.toContinuousLinearMap

private lemma lapPair_scalarTest {Ω : Region} {φ : Field}
    (hφ : test Ω φ) (i : Fin 2) :
    scalarTest univ (fun y => φ y i) := by
  refine ⟨(lapPairComponent i).contDiff.comp hφ.1, ?_, Set.subset_univ _⟩
  have hsub : Function.support (fun y => φ y i) ⊆ Function.support φ := by
    intro y hy
    change φ y i ≠ 0 at hy
    change φ y ≠ 0
    intro he
    exact hy (congrArg (fun z : Plane => z i) he)
  have hk : IsCompact (tsupport φ) := hφ.2.1
  exact IsCompact.of_isClosed_subset hk isClosed_closure (closure_mono hsub)

private lemma lapPair_partial {φ : Field} (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin 2) :
    partialAt j (fun y => φ y i) = fun x => jac φ x (i,j) := by
  funext x
  have hd : HasFDerivAt (fun y => φ y i)
      ((lapPairComponent i).comp (fderiv ℝ φ x)) x :=
    (lapPairComponent i).hasFDerivAt.comp x
      ((hφ.differentiable (by simp)) x).hasFDerivAt
  unfold partialAt
  rw [hd.fderiv]
  rfl

private lemma lapPair_zero {φ : Field} {x : Plane}
    (hx : x ∉ tsupport φ) : φ x = 0 := by
  by_contra h
  exact hx (subset_closure (show x ∈ Function.support φ from h))

private lemma lapPair_jac_zero {φ : Field} {x : Plane}
    (hx : x ∉ tsupport φ) : jac φ x = 0 := by
  have hc : IsClosed (tsupport φ) := isClosed_closure
  have hn : (tsupport φ)ᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds hx
  have he : φ =ᶠ[𝓝 x] (fun _ => (0 : Plane)) := by
    filter_upwards [hn] with y hy
    exact lapPair_zero hy
  have hd : fderiv ℝ φ x = 0 := by
    rw [he.fderiv_eq]
    simp
  unfold jac
  rw [hd]; rfl

private lemma lapPair_dot {Ω : Region} {φ : Field}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : Plane → E} {g : Plane → ℝ}
    (hφ : test Ω φ)
    (hw : ∀ x, x ∉ tsupport φ → w x = 0)
    (hg : ∀ x, inner ℝ (u x) (w x) = g x) :
    dotIntegral Ω u w = ∫ x, g x := by
  have hc : IsClosed (tsupport φ) := isClosed_closure
  have hs : MeasurableSet (tsupport φ) := hc.measurableSet
  have hi : (tsupport φ).indicator g = g := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · exact Set.indicator_of_mem hx g
    · rw [Set.indicator_of_notMem hx, ← hg x, hw x hx, inner_zero_right]
  have he : (fun x => inner ℝ (u x) (w x)) = g := funext hg
  unfold dotIntegral
  rw [he]
  calc
    (∫ x in Ω, g x) = ∫ x in Ω, (tsupport φ).indicator g x := by
      rw [hi]
    _ = ∫ x in tsupport φ, g x := by
      rw [integral_indicator hs, Measure.restrict_restrict hs,
        Set.inter_eq_left.mpr hφ.2.2.1]
    _ = ∫ x, g x := by
      rw [← integral_indicator hs, hi]

private lemma lapPair_inner {ι : Type} [Fintype ι]
    (v w : EuclideanSpace ℝ ι) :
    inner ℝ v w = ∑ i, v i * w i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

private lemma lapPair_expand (v : Fin 2 → Field) (φ : Field) (x : Plane) :
    inner ℝ (∑ j, fderiv ℝ (v j) x (basis j)) (φ x) =
      ∑ p : Fin 2 × Fin 2, jac (v p.2) x p * φ x p.1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, sum_inner]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact lapPair_inner (fderiv ℝ (v j) x (basis j)) (φ x)

private lemma lapPair_sum {ι : Type} [Fintype ι]
    (A B : ι → Plane → ℝ)
    (h : ∀ p, Integrable (A p) volume ∧ Integrable (B p) volume ∧
      (∫ x, B p x) = -(∫ x, A p x)) :
    (∫ x, ∑ p, A p x) = -(∫ x, ∑ p, B p x) := by
  have hsum (F : ι → Plane → ℝ) (hF : ∀ p, Integrable (F p) volume) :
      (∫ x, ∑ p, F p x) = ∑ p, ∫ x, F p x := by
    apply integral_finsetSum
    intro p _
    exact hF p
  rw [hsum A (fun p => (h p).1), hsum B (fun p => (h p).2.1),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [(h p).2.2, neg_neg]

theorem laplacian_pair {Ω : Region} {u φ : Field}
    (hu : ContDiff ℝ ∞ u) (hφ : test Ω φ) :
    dotIntegral Ω (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (basis i)) x (basis i)) φ =
      -dotIntegral Ω (jac u) (jac φ) := by
  let v : Fin 2 → Field := fun j y => fderiv ℝ u y (basis j)
  have hv : ∀ j, ContDiff ℝ ∞ (v j) := by
    intro j
    have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
    change ContDiff ℝ ∞ (fun y => fderiv ℝ u y (basis j))
    exact hd.clm_apply contDiff_const
  let A : Fin 2 × Fin 2 → Plane → ℝ :=
    fun p x => jac (v p.2) x p * φ x p.1
  let B : Fin 2 × Fin 2 → Plane → ℝ :=
    fun p x => jac u x p * jac φ x p
  have hpair : ∀ p, Integrable (A p) volume ∧ Integrable (B p) volume ∧
      (∫ x, B p x) = -(∫ x, A p x) := by
    rintro ⟨i, j⟩
    have hp := smooth_component_test (hv j) (lapPair_scalarTest hφ i) i j
    rw [lapPair_partial hφ.1 i j] at hp
    exact hp
  calc
    _ = ∫ x, ∑ p, A p x := by
      apply lapPair_dot hφ
      · intro x hx
        exact lapPair_zero hx
      · intro x
        exact lapPair_expand v φ x
    _ = -(∫ x, ∑ p, B p x) := lapPair_sum A B hpair
    _ = -dotIntegral Ω (jac u) (jac φ) := by
      apply congrArg Neg.neg
      symm
      apply lapPair_dot hφ
      · intro x hx
        exact lapPair_jac_zero hx
      · intro x
        exact lapPair_inner (jac u x) (jac φ x)

end ExteriorFlow
