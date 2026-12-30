-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Time differentiation of a compactly tested smooth field -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private theorem integral_time_aux {Ω : Region} {K : Set Plane}
    {F G : ℝ → Plane → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hK : IsCompact K)
    (hFs : Function.support (F t) ⊆ K)
    (hGs : ∀ s x, x ∉ K → G s x = 0)
    (hF : ContinuousOn (fun p : ℝ × Plane => F p.1 p.2) {p | -1 < p.1})
    (hG : ContinuousOn (fun p : ℝ × Plane => G p.1 p.2) {p | -1 < p.1})
    (hd : ∀ s : ℝ, -1 < s → ∀ x : Plane,
      HasDerivAt (fun r => F r x) (G s x) s) :
    Integrable (G t) (volume.restrict Ω) ∧
    HasDerivAt (fun s => ∫ x in Ω, F s x) (∫ x in Ω, G t x) t ∧
    ContinuousAt (fun s => ∫ x in Ω, G s x) t := by
  let μ : Measure Plane := volume.restrict Ω
  let I := Icc (t - 1 / 2) (t + 1 / 2)
  have ht' : -1 < t := by linarith
  have hI : ∀ s ∈ I, -1 < s := by
    intro s hs
    have hlo : t - 1 / 2 ≤ s := hs.1
    linarith
  have hn : ∀ᶠ s in 𝓝 t, s ∈ I :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hslice {H : ℝ → Plane → ℝ}
      (hc : ContinuousOn (fun p : ℝ × Plane => H p.1 p.2) {p | -1 < p.1})
      {s : ℝ} (hs : -1 < s) : Continuous (H s) := by
    have hi : Continuous (fun x : Plane => (s, x)) :=
      continuous_const.prodMk continuous_id
    exact continuousOn_univ.mp (hc.comp hi.continuousOn (fun _ _ => hs))
  have hFm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    hn.mono fun s hs => (hslice hF (hI s hs)).aestronglyMeasurable
  have hGm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s) μ :=
    hn.mono fun s hs => (hslice hG (hI s hs)).aestronglyMeasurable
  have hGm₀ : AEStronglyMeasurable (G t) μ :=
    (hslice hG ht').aestronglyMeasurable
  have hFi : Integrable (F t) μ := by
    have hc : HasCompactSupport (F t) := by
      change IsCompact (closure (Function.support (F t)))
      exact hK.of_isClosed_subset isClosed_closure
        (closure_minimal hFs hK.isClosed)
    have hi : Integrable (F t) volume :=
      (hslice hF ht').integrable_of_hasCompactSupport hc
    exact hi.restrict
  have hprod : IsCompact (I ×ˢ K) := isCompact_Icc.prod hK
  have hsub : I ×ˢ K ⊆ {p : ℝ × Plane | -1 < p.1} :=
    fun p hp => hI p.1 hp.1
  obtain ⟨C, hC⟩ := hprod.exists_bound_of_continuousOn (hG.mono hsub)
  let B : Plane → ℝ := K.indicator (fun _ => C)
  have hBi : Integrable B μ := by
    have hi : IntegrableOn (fun _ : Plane => C) K volume :=
      continuousOn_const.integrableOn_compact hK
    have hi' : Integrable B volume :=
      (integrable_indicator_iff hK.measurableSet).2 hi
    exact hi'.restrict
  have hB : ∀ s ∈ I, ∀ x : Plane, ‖G s x‖ ≤ B x := by
    intro s hs x
    by_cases hx : x ∈ K
    · simp only [B, Set.indicator_of_mem hx]
      exact hC (s, x) ⟨hs, hx⟩
    · simp [B, hx, hGs s x hx]
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hball : Metric.ball t (1 / 2 : ℝ) ⊆ I := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t (1 / 2 : ℝ),
      ‖G s x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x s hs => hB s (hball hs) x
  have hder : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t (1 / 2 : ℝ),
      HasDerivAt (fun r => F r x) (G s x) s :=
    Filter.Eventually.of_forall fun x s hs => hd s (hI s (hball hs)) x
  have hD : Integrable (G t) μ ∧
      HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, G t x ∂μ) t := by
    apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := B) (μ := μ)
    all_goals
      first
      | exact Metric.ball_mem_nhds t hpos
      | exact hFm
      | exact hFi
      | exact hGm₀
      | exact hbound
      | exact hBi
      | exact hder
  refine ⟨hD.1, hD.2, ?_⟩
  change Tendsto (fun s => ∫ x, G s x ∂μ) (𝓝 t) (𝓝 (∫ x, G t x ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence
    (F := G) (f := G t) (bound := B) hGm ?_ hBi ?_
  · exact hn.mono fun s hs => Filter.Eventually.of_forall (hB s hs)
  · refine Filter.Eventually.of_forall fun x => ?_
    have hi : Continuous (fun s : ℝ => (s, x)) :=
      continuous_id.prodMk continuous_const
    have hc : ContinuousOn (fun s : ℝ => G s x) (Ioi (-1 : ℝ)) :=
      hG.comp hi.continuousOn (fun _ hs => hs)
    exact hc.continuousAt (isOpen_Ioi.mem_nhds ht')

theorem differentiate_test {Ω : Region} {u : PathField} {φ : Field}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => u p.1 p.2) {p | -1 < p.1})
    (hφ : test Ω φ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun x => inner ℝ (deriv (fun s => u s x) t) (φ x)) (volume.restrict Ω) ∧
    HasDerivAt (fun s => dotIntegral Ω (u s) φ)
      (dotIntegral Ω (fun x => deriv (fun s => u s x) t) φ) t ∧
    ContinuousAt (fun s => dotIntegral Ω (fun x => deriv (fun r => u r x) s) φ) t := by
  let U : Set (ℝ × Plane) := {p | -1 < p.1}
  let f : ℝ × Plane → Plane := fun p => u p.1 p.2
  let F : ℝ → Plane → ℝ := fun s x => inner ℝ (u s x) (φ x)
  let G : ℝ → Plane → ℝ :=
    fun s x => inner ℝ (deriv (fun r => u r x) s) (φ x)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hf : ContDiffOn ℝ ∞ f U := hu
  have hdf : ContinuousOn (fderiv ℝ f) U := by
    intro p hp
    exact ((hf.contDiffAt (hU.mem_nhds hp)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  have htime (s : ℝ) (hs : -1 < s) (x : Plane) :
      HasDerivAt (fun r => u r x) (fderiv ℝ f (s, x) (1, 0)) s := by
    have hp : (s, x) ∈ U := hs
    have hd : DifferentiableAt ℝ f (s, x) :=
      (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hi : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    exact hd.hasFDerivAt.comp_hasDerivAt s hi
  have hφc : ContinuousOn (fun p : ℝ × Plane => φ p.2) U :=
    (hφ.1.continuous.comp continuous_snd).continuousOn
  have hFc : ContinuousOn (fun p : ℝ × Plane => F p.1 p.2) U :=
    hf.continuousOn.inner hφc
  have hGc : ContinuousOn (fun p : ℝ × Plane => G p.1 p.2) U := by
    have ha : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ f p (1, 0)) U :=
      hdf.clm_apply continuousOn_const
    have hb : ContinuousOn (fun p : ℝ × Plane =>
        inner ℝ (fderiv ℝ f p (1, 0)) (φ p.2)) U :=
      ha.inner hφc
    apply hb.congr
    rintro ⟨s, x⟩ hs
    exact congrArg (fun v : Plane => inner ℝ v (φ x)) (htime s hs x).deriv
  have hpair (s : ℝ) (hs : -1 < s) (x : Plane) :
      HasDerivAt (fun r => F r x) (G s x) s := by
    have he (v : Plane) : innerSL ℝ (φ x) v = inner ℝ v (φ x) := by
      change inner ℝ (φ x) v = inner ℝ v (φ x)
      exact real_inner_comm _ _
    have hl : HasDerivAt (fun r => innerSL ℝ (φ x) (u r x))
        (innerSL ℝ (φ x) (deriv (fun r => u r x) s)) s :=
      (innerSL ℝ (φ x)).hasFDerivAt.comp_hasDerivAt s
        (htime s hs x).differentiableAt.hasDerivAt
    simp only [he] at hl
    exact hl
  have hFs : Function.support (F t) ⊆ tsupport φ := by
    intro x hx
    change F t x ≠ 0 at hx
    apply subset_closure
    change φ x ≠ 0
    intro he
    exact hx (by simp [F, he])
  have hGs : ∀ s x, x ∉ tsupport φ → G s x = 0 := by
    intro s x hx
    have he : φ x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support φ from hn))
    simp [G, he]
  exact integral_time_aux (Ω := Ω) (K := tsupport φ) (F := F) (G := G)
    ht hφ.2.1 hFs hGs hFc hGc hpair

end ExteriorFlow
