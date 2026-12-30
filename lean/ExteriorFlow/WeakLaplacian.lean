-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.FixedTests
public import ExteriorFlow.LaplacianPair

/-! # Testing a weak gradient by the derivative of a compact field -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private def wlDir (ψ : Field) (j : Fin 2) : Field :=
  fun x => fderiv ℝ ψ x (basis j)

private def wlCoord {ι : Type} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        rfl }
  L.toContinuousLinearMap

private lemma wl_zero {E : Type} [Zero E] {f : Plane → E} {x : Plane}
    (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra h
  exact hx (subset_closure (show x ∈ Function.support f from h))

private lemma wl_support {E : Type} [Zero E] {ψ : Field} {f : Plane → E}
    (h : ∀ x ∉ tsupport ψ, f x = 0) :
    tsupport f ⊆ tsupport ψ := by
  have hs : Function.support f ⊆ tsupport ψ := by
    intro x hx
    by_contra hn
    exact hx (h x hn)
  exact closure_minimal hs (show IsClosed (tsupport ψ) from isClosed_closure)

private lemma wl_compact {E : Type} [Zero E] {ψ : Field} {f : Plane → E}
    (hk : HasCompactSupport ψ) (hs : tsupport f ⊆ tsupport ψ) :
    HasCompactSupport f := by
  have hc : IsCompact (tsupport ψ) := hk
  exact hc.of_isClosed_subset (show IsClosed (tsupport f) from isClosed_closure) hs

private lemma wl_dir_smooth {ψ : Field} (h : ContDiff ℝ ∞ ψ) (j : Fin 2) :
    ContDiff ℝ ∞ (wlDir ψ j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) :=
    h.fderiv_right (by simp)
  have hc : ContDiff ℝ ∞ (fun _ : Plane => basis j) := contDiff_const
  exact hd.clm_apply hc

private lemma wl_dir_support (ψ : Field) (j : Fin 2) :
    tsupport (wlDir ψ j) ⊆ tsupport ψ := by
  apply wl_support
  intro x hx
  have hc : IsClosed (tsupport ψ) := isClosed_closure
  have hn : (tsupport ψ)ᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds hx
  have he : ψ =ᶠ[𝓝 x] (fun _ => (0 : Plane)) := by
    filter_upwards [hn] with y hy
    exact wl_zero (f := ψ) (x := y) hy
  have hd : fderiv ℝ ψ x = fderiv ℝ (fun _ : Plane => (0 : Plane)) x :=
    he.fderiv_eq
  simp [wlDir, hd]

private lemma wl_second_support (ψ : Field) (j : Fin 2) :
    tsupport (wlDir (wlDir ψ j) j) ⊆ tsupport ψ :=
  (wl_dir_support (wlDir ψ j) j).trans (wl_dir_support ψ j)

private lemma wl_coord_test {Ω : Region} {ψ v : Field}
    (hp : test Ω ψ) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport v ⊆ tsupport ψ) (i : Fin 2) :
    scalarTest Ω (fun x => v x i) := by
  have hi : tsupport (fun x => v x i) ⊆ tsupport v := by
    apply wl_support
    intro x hx
    change wlCoord i (v x) = 0
    rw [wl_zero hx, map_zero]
  have hi' := hi.trans hs
  exact ⟨(wlCoord i).contDiff.comp hv, wl_compact hp.2.1 hi',
    hi'.trans hp.2.2.1⟩

private lemma wl_partial {v : Field} (hv : ContDiff ℝ ∞ v) (i j : Fin 2) :
    partialAt j (fun y => v y i) = fun x => wlDir v j x i := by
  funext x
  have hd : HasFDerivAt (fun y => v y i)
      ((wlCoord i).comp (fderiv ℝ v x)) x :=
    (wlCoord i).hasFDerivAt.comp x
      ((hv.differentiable (by simp)) x).hasFDerivAt
  exact congrArg (fun A : Plane →L[ℝ] ℝ => A (basis j)) hd.fderiv

private lemma wl_integrable {ι : Type} [Fintype ι] {Ω : Region}
    {v : Plane → EuclideanSpace ℝ ι} {g : Plane → ℝ}
    (hv : MemLp v 2 (volume.restrict Ω)) (i : ι)
    (hg : scalarTest Ω g) :
    Integrable (fun x => v x i * g x) (volume.restrict Ω) := by
  have hvi : MemLp (fun x => v x i) 2 (volume.restrict Ω) := by
    refine hv.of_le ?_ ?_
    · exact (wlCoord i).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable
    · filter_upwards with x
      exact PiLp.norm_apply_le (v x) i
  have hgm : MemLp g 2 volume := by
    apply hg.1.continuous.memLp_of_hasCompactSupport
    exact hg.2.1
  have hgr : MemLp g 2 (volume.restrict Ω) :=
    hgm.mono_measure Measure.restrict_le_self
  exact hvi.integrable_mul hgr

private lemma wl_local_integrable {Ω : Region} {u : Field} {g : Plane → ℝ}
    (hui : localL2 (Ω.indicator u)) (i : Fin 2) (hg : scalarTest Ω g) :
    Integrable (fun x => u x i * g x) (volume.restrict Ω) := by
  have hk : IsCompact (tsupport g) := hg.2.1
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : Plane => x) (tsupport g) from
      continuous_id.continuousOn)
  let R : ℝ := |C| + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  let B : Region := Metric.ball 0 R
  have hB : MeasurableSet B := measurableSet_ball
  have hs : tsupport g ⊆ B := by
    intro x hx
    change dist x (0 : Plane) < |C| + 1
    rw [dist_zero_right]
    have hxC : ‖x‖ ≤ C := hC x hx
    exact lt_of_le_of_lt (hxC.trans (le_abs_self C)) (lt_add_one _)
  have hw : MemLp (B.indicator (Ω.indicator u)) 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr (hui R hR)
  have he : (fun x => u x i * g x) =
      (fun x => B.indicator (Ω.indicator u) x i * g x) := by
    funext x
    by_cases hx : x ∈ tsupport g
    · simp [Set.indicator_of_mem (hs hx),Set.indicator_of_mem (hg.2.2 hx)]
    · simp [wl_zero hx]
  rw [he]
  exact wl_integrable (hw.mono_measure Measure.restrict_le_self) i hg

private lemma wl_inner {ι : Type} [Fintype ι] (v w : EuclideanSpace ℝ ι) :
    inner ℝ v w = ∑ i, v i * w i := by
  change (∑ i, inner ℝ (v i) (w i)) = _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm (w i) (v i)

private lemma wl_lap_expand (v : Plane) (ψ : Field) (x : Plane) :
    inner ℝ v (lapTest ψ x) =
      ∑ p : Fin 2 × Fin 2, v p.1 * wlDir (wlDir ψ p.2) p.2 x p.1 := by
  change inner ℝ v (∑ j : Fin 2, wlDir (wlDir ψ j) j x) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.sum_univ_two, inner_add_right]
  simp only [wl_inner, Fin.sum_univ_two]

private lemma wl_integral_sum {ι : Type} [Fintype ι] {μ : Measure Plane}
    {f : ι → Plane → ℝ} (h : ∀ i, Integrable (f i) μ) :
    (∫ x, ∑ i, f i x ∂μ) = ∑ i, ∫ x, f i x ∂μ := by
  apply integral_finsetSum
  intro i _
  exact h i

theorem weak_lap_test {Ω : Region} {ψ u : Field} (_ho : IsOpen Ω)
    (hui : localL2 (Ω.indicator u))
    (hp : test Ω ψ) (hu : ∃ G, weakJac Ω u G) :
    dotIntegral Ω (grad Ω u) (jac ψ) = -dotIntegral Ω u (lapTest ψ) := by
  have hg := grad_of_exists hu
  have hfirst : ∀ p : Fin 2 × Fin 2,
      scalarTest Ω (fun x => wlDir ψ p.2 x p.1) := by
    intro p
    exact wl_coord_test hp (wl_dir_smooth hp.1 p.2)
      (wl_dir_support ψ p.2) p.1
  have hsecond : ∀ p : Fin 2 × Fin 2,
      scalarTest Ω (fun x => wlDir (wlDir ψ p.2) p.2 x p.1) := by
    intro p
    exact wl_coord_test hp (wl_dir_smooth (wl_dir_smooth hp.1 p.2) p.2)
      (wl_second_support ψ p.2) p.1
  let A : Fin 2 × Fin 2 → Plane → ℝ :=
    fun p x => grad Ω u x p * wlDir ψ p.2 x p.1
  let B : Fin 2 × Fin 2 → Plane → ℝ :=
    fun p x => u x p.1 * wlDir (wlDir ψ p.2) p.2 x p.1
  have hA : ∀ p, Integrable (A p) (volume.restrict Ω) := by
    intro p
    exact wl_integrable hg.1 p (hfirst p)
  have hB : ∀ p, Integrable (B p) (volume.restrict Ω) := by
    intro p
    exact wl_local_integrable hui p.1 (hsecond p)
  have hpair : ∀ p, (∫ x in Ω, B p x) = -(∫ x in Ω, A p x) := by
    intro p
    have he := hg.2 _ (hfirst p) p.1 p.2
    rw [wl_partial (wl_dir_smooth hp.1 p.2) p.1 p.2] at he
    exact he
  have hleft : dotIntegral Ω (grad Ω u) (jac ψ) =
      ∫ x in Ω, ∑ p, A p x := by
    unfold dotIntegral
    apply integral_congr_ae
    filter_upwards with x
    exact wl_inner (grad Ω u x) (jac ψ x)
  have hright : dotIntegral Ω u (lapTest ψ) =
      ∫ x in Ω, ∑ p, B p x := by
    unfold dotIntegral
    apply integral_congr_ae
    filter_upwards with x
    exact wl_lap_expand (u x) ψ x
  rw [hleft, hright, wl_integral_sum hA, wl_integral_sum hB,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [hpair p, neg_neg]

theorem lap_test_compact {Ω : Region} {ψ : Field} (hp : test Ω ψ) :
    Continuous (lapTest ψ) ∧ HasCompactSupport (lapTest ψ) ∧
      tsupport (lapTest ψ) ⊆ tsupport ψ := by
  have hc : ∀ j : Fin 2, Continuous (wlDir (wlDir ψ j) j) := by
    intro j
    exact (wl_dir_smooth (wl_dir_smooth hp.1 j) j).continuous
  have hs : tsupport (lapTest ψ) ⊆ tsupport ψ := by
    apply wl_support
    intro x hx
    change (∑ j : Fin 2, wlDir (wlDir ψ j) j x) = 0
    apply Finset.sum_eq_zero
    intro j _
    exact wl_zero (f := wlDir (wlDir ψ j) j) (x := x)
      (fun h => hx (wl_second_support ψ j h))
  refine ⟨?_, wl_compact hp.2.1 hs, hs⟩
  change Continuous (fun x => ∑ j : Fin 2, wlDir (wlDir ψ j) j x)
  simp only [Fin.sum_univ_two]
  exact (hc 0).add (hc 1)

end ExteriorFlow
