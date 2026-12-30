-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Control of a continuous scalar profile by translated interval averages -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {s t p q σ : ℝ}

private theorem moving_primitive {g : ℝ → ℝ} (hg : ContinuousOn g (Icc s t))
    (hp : p ∈ Ioo s t) (σ : ℝ) :
    HasDerivAt (fun h => ∫ x in s..(p + σ*h), g x) (g p * σ) 0 := by
  have hi : IntervalIntegrable g volume s p := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.1.le]
    exact hg.mono (Icc_subset_Icc le_rfl hp.2.le)
  have hd : HasDerivAt (fun y => ∫ x in s..y, g x) (g p) p :=
    intervalIntegral.integral_hasDerivAt_right hi
      ⟨Icc s t, Icc_mem_nhds hp.1 hp.2, hg.aestronglyMeasurable measurableSet_Icc⟩
      (hg.continuousAt (Icc_mem_nhds hp.1 hp.2))
  have hlin : HasDerivAt (fun h : ℝ => p + σ*h) σ 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul σ).const_add p)
  have hd' : HasDerivAt (fun y => ∫ x in s..y, g x) (g p) (p + σ*0) := by simpa
  exact hd'.comp 0 hlin

private theorem time_shift_estimate {g A : ℝ → ℝ} (hg : ContinuousOn g (Icc s t))
    (hA : IntervalIntegrable A volume s t)
    (hp : p ∈ Ioo s t) (hq : q ∈ Ioo s t) (hpq : p ≤ q)
    (hb : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ d > 0, r + σ*d ∈ Icc s t →
      g r - g (r+σ*d) ≤ d * A r) :
    σ * (g p - g q) ≤ ∫ x in p..q, A x := by
  have hs := hp.1.trans hp.2
  let J (r d : ℝ) := ∫ x in s..(r + σ*d), g x
  have hi (r : ℝ) (hr : r ∈ Icc s t) : IntervalIntegrable g volume s r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.1]
    exact hg.mono (Icc_subset_Icc le_rfl hr.2)
  have hA' : IntervalIntegrable A volume p q := by
    apply hA.mono_set
    rw [uIcc_of_le hpq,uIcc_of_le hs.le]
    exact Icc_subset_Icc hp.1.le hq.2.le
  have hd : HasDerivAt (fun h => J p h - J q h) (g p * σ - g q * σ) 0 :=
    (moving_primitive hg hp σ).sub (moving_primitive hg hq σ)
  rw [show σ * (g p - g q) = g p * σ - g q * σ by ring]
  apply le_of_tendsto hd.tendsto_slope_zero_right
  have near (r : ℝ) (hr : r ∈ Ioo s t) :
      ∀ᶠ d in 𝓝[>] (0:ℝ), r + σ*d ∈ Icc s t := by
    have h : ContinuousAt (fun d : ℝ => r + σ*d) 0 := by fun_prop
    exact h.continuousWithinAt.eventually (by simpa only [mul_zero,add_zero] using (show ∀ᶠ x in 𝓝 r, x ∈ Icc s t from Icc_mem_nhds hr.1 hr.2))
  filter_upwards [near p hp,near q hq,self_mem_nhdsWithin] with d hpd hqd hdpos
  have hdpos' : 0 < d := hdpos
  have sub : Icc p q ⊆ Ioo s t := fun _ hr => ⟨hp.1.trans_le hr.1, hr.2.trans_lt hq.2⟩
  have shifted (r : ℝ) (hr : r ∈ Icc p q) : r + σ*d ∈ Icc s t :=
    ⟨hpd.1.trans (add_le_add_left hr.1 _), (add_le_add_left hr.2 _).trans hqd.2⟩
  have i₁ : IntervalIntegrable g volume p q :=
    (hi p (Ioo_subset_Icc_self hp)).symm.trans (hi q (Ioo_subset_Icc_self hq))
  have i₂ : IntervalIntegrable (fun r => g (r+σ*d)) volume p q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    exact hg.comp (continuousOn_id.add continuousOn_const) (fun r hr => shifted r hr)
  have hineq := intervalIntegral.integral_mono_ae_restrict hpq (i₁.sub i₂) (hA'.const_mul d)
    (by
      filter_upwards [hb.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)),
        ae_restrict_mem measurableSet_Icc] with r hb' hr
      exact hb' _ hdpos' (shifted r hr))
  rw [intervalIntegral.integral_sub i₁ i₂,intervalIntegral.integral_comp_add_right g,
      intervalIntegral.integral_const_mul,← intervalIntegral.integral_interval_sub_left
        (hi q (Ioo_subset_Icc_self hq)) (hi p (Ioo_subset_Icc_self hp)),
      ← intervalIntegral.integral_interval_sub_left (hi _ hqd) (hi _ hpd)] at hineq
  simp only [smul_eq_mul,zero_add,J,mul_zero,add_zero]
  rw [inv_mul_le_iff₀ hdpos']
  linarith only [hineq]

private theorem extend_comparison {y E : ℝ → ℝ} (hst : s < t)
    (hy : ContinuousOn y (Icc s t)) (hE : ContinuousOn E (Icc s t))
    (hm : ∀ p ∈ Ioo s t, ∀ q ∈ Ioo s t, p ≤ q → |y p-y q| ≤ E q - E p)
    (hp : p ∈ Icc s t) (hq : q ∈ Icc s t) : dist (y p) (y q) ≤ dist (E p) (E q) := by
  have he (r : ℝ) (hr : r ∈ Ioo s t) (u : ℝ) (hu : u ∈ Ioo s t) :
      dist (y r) (y u) ≤ dist (E r) (E u) := by
    rcases le_total r u with h|h
    · rw [Real.dist_eq,dist_comm,Real.dist_eq]
      exact (hm _ hr _ hu h).trans (le_abs_self _)
    · rw [dist_comm,Real.dist_eq,Real.dist_eq]
      exact (hm _ hu _ hr h).trans (le_abs_self _)
  rw [← closure_Ioo hst.ne] at hp hq hy hE
  simp only [Real.dist_eq] at he ⊢
  have hr (r : ℝ) (hr : r ∈ Ioo s t) : |y r - y q| ≤ |E r - E q| :=
    le_on_closure (he r hr) (continuousOn_const.sub hy).abs (continuousOn_const.sub hE).abs hq
  exact le_on_closure hr (hy.sub continuousOn_const).abs (hE.sub continuousOn_const).abs hp

theorem ac_by_one_sided_increments {y W A : ℝ → ℝ} (hst : s < t)
    (hy : ContinuousOn y (Icc s t)) (hW : AbsolutelyContinuousOnInterval W s t)
    (hA : IntervalIntegrable A volume s t)
    (hinc : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ u ∈ Icc s t,
      y r - y u ≤ |u-r| * A r + |W u - W r|)
    (hw : MonotoneOn W (Icc s t)) :
    AbsolutelyContinuousOnInterval y s t := by
  let F := fun x => ∫ r in s..x, A r
  have he : AbsolutelyContinuousOnInterval (fun x => F x + W x) s t :=
    (hA.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add hW
  have hc := hW.continuousOn
  have hcc := he.continuousOn
  rw [uIcc_of_le hst.le] at hc hcc
  have hm (p : ℝ) (hp : p ∈ Ioo s t) (q : ℝ) (hq : q ∈ Ioo s t) (hl : p ≤ q) :
      |y p-y q| ≤ (F q + W q) - (F p + W p) := by
    have h₁ : (1:ℝ) * ((y p + W p) - (y q + W q)) ≤ ∫ x in p..q, A x := by
      refine time_shift_estimate (σ := 1) (hy.add hc) hA hp hq hl ?_
      filter_upwards [hinc,ae_restrict_mem measurableSet_Ioo] with r h hr
      intro d hd hrd
      have hi := h _ hrd
      have hle : r ≤ r + 1*d := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr (hw (Ioo_subset_Icc_self hr) hrd hle))] at hi
      simp only [Pi.add_apply]
      linarith only [hi]
    have h₂ : (-1:ℝ) * ((y p - W p) - (y q - W q)) ≤ ∫ x in p..q, A x := by
      refine time_shift_estimate (σ := -1) (hy.sub hc) hA hp hq hl ?_
      filter_upwards [hinc,ae_restrict_mem measurableSet_Ioo] with r h hr
      intro d hd hrd
      have hi := h _ hrd
      have hle : r + -1*d ≤ r := by linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle),
        abs_of_nonpos (sub_nonpos.mpr (hw hrd (Ioo_subset_Icc_self hr) hle))] at hi
      simp only [Pi.sub_apply]
      linarith only [hi]
    have hi (x : ℝ) (hx : x ∈ Ioo s t) : IntervalIntegrable A volume s x := by
      apply hA.mono_set
      rw [uIcc_of_le hx.1.le,uIcc_of_le hst.le]
      exact Icc_subset_Icc le_rfl hx.2.le
    have hid : F q - F p = ∫ x in p..q, A x :=
      intervalIntegral.integral_interval_sub_left (hi _ hq) (hi _ hp)
    exact abs_le.mpr ⟨by linarith only [h₂,hid],by linarith only [h₁,hid]⟩
  rw [absolutelyContinuousOnInterval_iff] at he ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := he ε hε
  refine ⟨δ,hδ,fun E hE hs => lt_of_le_of_lt ?_ (h E hE hs)⟩
  apply Finset.sum_le_sum
  intro i hi
  have hmem := hE.left i hi
  rw [uIcc_of_le hst.le] at hmem
  exact extend_comparison hst hy hcc hm hmem.1 hmem.2

end ExteriorFlow
