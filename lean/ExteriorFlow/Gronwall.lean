-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Integral Gronwall inequality with dissipation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma subinterval_integrable {s t x y : ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume s t)
    (hsx : s ≤ x) (hxy : x ≤ y) (hyt : y ≤ t) :
    IntervalIntegrable w volume x y := by
  apply hw.mono_set
  rw [uIcc_of_le hxy, uIcc_of_le (hsx.trans (hxy.trans hyt))]
  exact Icc_subset_Icc hsx hyt

private lemma subinterval_ae {s t x y : ℝ} {p : ℝ → Prop}
    (hsx : s ≤ x) (hyt : y ≤ t)
    (hp : ∀ᵐ r ∂volume.restrict (Ioo s t), p r) :
    ∀ᵐ r ∂volume.restrict (Ioo x y), p r := by
  have hμ : volume.restrict (Ioo x y) ≤ volume.restrict (Ioo s t) :=
    Measure.restrict_mono (Ioo_subset_Ioo hsx hyt) le_rfl
  exact ae_mono hμ hp

private lemma integral_le_of_ae_Ioo {x y : ℝ} {u v : ℝ → ℝ}
    (hxy : x ≤ y)
    (hu : IntervalIntegrable u volume x y)
    (hv : IntervalIntegrable v volume x y)
    (h : ∀ᵐ r ∂volume.restrict (Ioo x y), u r ≤ v r) :
    (∫ r in x..y, u r) ≤ ∫ r in x..y, v r := by
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ y := by
    rw [ae_iff]
    simp
  have h' : ∀ᵐ r ∂volume.restrict (Ioc x y), u r ≤ v r := by
    rw [ae_restrict_iff' measurableSet_Ioo] at h
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h, hne] with r hr hrne
    intro hrI
    exact hr ⟨hrI.1, lt_of_le_of_ne hrI.2 hrne⟩
  rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
  exact integral_mono_ae hu.1 hv.1 h'

private lemma primitive_increment {s t x y : ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume s t)
    (hsx : s ≤ x) (hxy : x ≤ y) (hyt : y ≤ t) :
    (∫ r in s..y, w r) - (∫ r in s..x, w r) = ∫ r in x..y, w r := by
  have hx := subinterval_integrable hw (le_refl s) hsx (hxy.trans hyt)
  have hy := subinterval_integrable hw hsx hxy hyt
  rw [← intervalIntegral.integral_add_adjacent_intervals hx hy]
  ring

private lemma primitive_mono {s t : ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume s t)
    (hw₀ : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ w r) :
    MonotoneOn (fun x => ∫ r in s..x, w r) (Icc s t) := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  rw [primitive_increment hw hx.1 hxy hy.2]
  have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x y :=
    intervalIntegrable_const
  have hle := integral_le_of_ae_Ioo hxy hz
    (subinterval_integrable hw hx.1 hxy hy.2)
    (subinterval_ae hx.1 hy.2 hw₀)
  simpa using hle

private lemma primitive_continuous {s t : ℝ} {w : ℝ → ℝ}
    (hst : s ≤ t) (hw : IntervalIntegrable w volume s t) :
    ContinuousOn (fun x => ∫ r in s..x, w r) (Icc s t) := by
  have hs : s ∈ uIcc s t := by
    rw [uIcc_of_le hst]
    exact ⟨le_rfl, hst⟩
  simpa only [uIcc_of_le hst] using
    (hw.absolutelyContinuousOnInterval_intervalIntegral hs).continuousOn

private lemma exp_slope_bound {u v C K : ℝ} (huv : u ≤ v)
    (hu : K ≤ C * Real.exp u) (hv : K ≤ C * Real.exp v) :
    (v - u) * K ≤ C * Real.exp v - C * Real.exp u := by
  rcases le_total 0 C with hC | hC
  · have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u))
      (mul_nonneg hC (Real.exp_pos u).le)
    rw [mul_assoc C (Real.exp u) (Real.exp (v - u)),
      ← Real.exp_add, show u + (v - u) = v by ring] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr huv)]
  · have h := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (u - v))
      (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos v).le)
    rw [mul_assoc C (Real.exp v) (Real.exp (u - v)),
      ← Real.exp_add, show v + (u - v) = u by ring] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr huv)]

private lemma exponential_comparison {s t : ℝ} {A G : ℝ → ℝ}
    (hst : s ≤ t)
    (hA : ContinuousOn A (Icc s t))
    (hG : ContinuousOn G (Icc s t))
    (hAs : A s = 0)
    (hAm : MonotoneOn A (Icc s t))
    (hinc : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → ∀ K : ℝ,
      (∀ r ∈ Ioo x y, G r ≤ K) →
        G y - G x ≤ (A y - A x) * K) :
    G t ≤ Real.exp (A t) * G s := by
  by_contra! hbad
  have hgap : G s < G t / Real.exp (A t) := by
    apply (lt_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact hbad
  obtain ⟨w, hsw, hwt⟩ := exists_between hgap
  have hden : 0 < t + 1 - s := by linarith
  let e := (w - G s) / (t + 1 - s)
  have he : 0 < e := div_pos (sub_pos.mpr hsw) hden
  let H : ℝ → ℝ := fun r => (G r + e * (t + 1 - r)) / Real.exp (A r)
  have hE : ContinuousOn (fun r => Real.exp (A r)) (Icc s t) :=
    Real.continuous_exp.comp_continuousOn hA
  have hlin : ContinuousOn (fun r : ℝ => e * (t + 1 - r)) (Icc s t) := by
    fun_prop
  have hH : ContinuousOn H (Icc s t) := by
    exact (hG.add hlin).div hE (fun r _ => (Real.exp_pos _).ne')
  have hsH : H s = w := by
    have heq : e * (t + 1 - s) = w - G s :=
      div_mul_cancel₀ _ hden.ne'
    change (G s + e * (t + 1 - s)) / Real.exp (A s) = w
    rw [hAs, Real.exp_zero, div_one, heq]
    ring
  have htH : w < H t := by
    apply hwt.trans_le
    change G t / Real.exp (A t) ≤
      (G t + e * (t + 1 - t)) / Real.exp (A t)
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg he.le (by linarith)))
      (Real.exp_pos _).le
  have hsI : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have htI : t ∈ Icc s t := ⟨hst, le_rfl⟩
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hsI⟩ hH
  have hHz : H s < H z := by
    rw [hsH]
    exact htH.trans_le (hzmax htI)
  have hsz : s < z :=
    lt_of_le_of_ne hz.1 (fun h => hHz.ne (congrArg H h))
  let C := H z
  have hC : C * Real.exp (A z) = G z + e * (t + 1 - z) :=
    div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hgz : G z < C * Real.exp (A z) := by
    rw [hC]
    exact lt_add_of_pos_right _ (mul_pos he (by linarith [hz.2]))
  obtain ⟨K, hgK, hKC⟩ := exists_between hgz
  have hCE : ContinuousOn (fun r => C * Real.exp (A r)) (Icc s t) :=
    continuousOn_const.mul hE
  have h₁ : Tendsto G (𝓝[Icc s t] z) (𝓝 (G z)) := hG z hz
  have h₂ : Tendsto (fun r => C * Real.exp (A r))
      (𝓝[Icc s t] z) (𝓝 (C * Real.exp (A z))) := hCE z hz
  have hm₁ : G ⁻¹' Iio K ∈ 𝓝[Icc s t] z :=
    h₁ (Iio_mem_nhds hgK)
  have hm₂ : (fun r => C * Real.exp (A r)) ⁻¹' Ioi K ∈ 𝓝[Icc s t] z :=
    h₂ (Ioi_mem_nhds hKC)
  have hm : {r | G r < K ∧ K < C * Real.exp (A r)} ∈ 𝓝[Icc s t] z :=
    inter_mem hm₁ hm₂
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hm
  obtain ⟨y, hyl, hyz⟩ :=
    exists_between (max_lt hsz (sub_lt_self z hδ))
  have hsy : s < y := (le_max_left _ _).trans_lt hyl
  have hyδ : z - δ < y := (le_max_right _ _).trans_lt hyl
  have hyI : y ∈ Icc s t := ⟨hsy.le, hyz.le.trans hz.2⟩
  have hnear : ∀ r ∈ Icc y z, G r < K ∧ K < C * Real.exp (A r) := by
    intro r hr
    have hrI : r ∈ Icc s t := ⟨hsy.le.trans hr.1, hr.2.trans hz.2⟩
    have hrball : r ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [hr.1]
    exact hball ⟨hrball, hrI⟩
  have hupper : G z - G y ≤ (A z - A y) * K := by
    apply hinc y hyI z hz hyz.le K
    intro r hr
    exact (hnear r ⟨hr.1.le, hr.2.le⟩).1.le
  have hslope := exp_slope_bound (hAm hyI hz hyz.le)
    (hnear y ⟨le_rfl, hyz.le⟩).2.le hKC.le
  have hHy : H y ≤ C := hzmax hyI
  have hyle : G y + e * (t + 1 - y) ≤ C * Real.exp (A y) :=
    (div_le_iff₀ (Real.exp_pos _)).mp hHy
  have hstrict : e * (t + 1 - z) < e * (t + 1 - y) :=
    mul_lt_mul_of_pos_left (by linarith) he
  linarith only [hupper, hslope, hyle, hC, hstrict]

theorem gronwall_dissipation {s t : ℝ} (hst : s ≤ t) {f a b d : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f s t)
    (ha : IntervalIntegrable a volume s t) (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t)
    (ha₀ : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ a r)
    (hb₀ : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ b r)
    (hd₀ : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ d r)
    (h : ∀ᵐ r ∂volume.restrict (Ioo s t), deriv f r + d r ≤ a r * f r + b r) :
    f t + (∫ r in s..t, d r) ≤ Real.exp (∫ r in s..t, a r) * (f s + ∫ r in s..t, b r) := by
  let A : ℝ → ℝ := fun x => ∫ r in s..x, a r
  let G : ℝ → ℝ := fun x =>
    f x + (∫ r in s..x, d r) + ((∫ r in s..t, b r) - (∫ r in s..x, b r))
  have hA : ContinuousOn A (Icc s t) := primitive_continuous hst ha
  have hfc : ContinuousOn f (Icc s t) := by
    simpa only [uIcc_of_le hst] using hf.continuousOn
  have hG : ContinuousOn G (Icc s t) := by
    exact (hfc.add (primitive_continuous hst hd)).add
      (continuousOn_const.sub (primitive_continuous hst hb))
  have hAs : A s = 0 := by simp [A]
  have hAm : MonotoneOn A (Icc s t) := primitive_mono ha ha₀
  have hBm := primitive_mono hb hb₀
  have hDm := primitive_mono hd hd₀
  have hfG : ∀ r ∈ Icc s t, f r ≤ G r := by
    intro r hr
    have hD := hDm (show s ∈ Icc s t from ⟨le_rfl, hst⟩) hr hr.1
    have hB := hBm hr (show t ∈ Icc s t from ⟨hst, le_rfl⟩) hr.2
    simp only [intervalIntegral.integral_same] at hD
    dsimp only [G]
    linarith only [hD, hB]
  have hinc : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → ∀ K : ℝ,
      (∀ r ∈ Ioo x y, G r ≤ K) →
        G y - G x ≤ (A y - A x) * K := by
    intro x hx y hy hxy K hK
    have hfxy : AbsolutelyContinuousOnInterval f x y := by
      apply hf.mono
      rw [uIcc_of_le hxy, uIcc_of_le hst]
      exact Icc_subset_Icc hx.1 hy.2
    have haxy := subinterval_integrable ha hx.1 hxy hy.2
    have hbxy := subinterval_integrable hb hx.1 hxy hy.2
    have hdxy := subinterval_integrable hd hx.1 hxy hy.2
    have hder := hfxy.intervalIntegrable_deriv
    have hsum : IntervalIntegrable (fun r => deriv f r + d r) volume x y :=
      hder.add hdxy
    have hleft : IntervalIntegrable (fun r => deriv f r + d r - b r) volume x y :=
      hsum.sub hbxy
    have hright : IntervalIntegrable (fun r => a r * K) volume x y :=
      haxy.mul_const K
    have hle : (∫ r in x..y, (deriv f r + d r - b r)) ≤
        ∫ r in x..y, a r * K := by
      apply integral_le_of_ae_Ioo hxy hleft hright
      filter_upwards [subinterval_ae hx.1 hy.2 h,
        subinterval_ae hx.1 hy.2 ha₀,
        ae_restrict_mem measurableSet_Ioo] with r hr har hrxy
      have hrI : r ∈ Icc s t :=
        ⟨hx.1.trans hrxy.1.le, hrxy.2.le.trans hy.2⟩
      have hfr : f r ≤ K := (hfG r hrI).trans (hK r hrxy)
      exact (sub_le_iff_le_add.mpr hr).trans (mul_le_mul_of_nonneg_left hfr har)
    rw [intervalIntegral.integral_sub hsum hbxy,
      intervalIntegral.integral_add hder hdxy,
      hfxy.integral_deriv_eq_sub, intervalIntegral.integral_mul_const] at hle
    dsimp only [G, A]
    rw [primitive_increment ha hx.1 hxy hy.2]
    linarith only [hle, primitive_increment hd hx.1 hxy hy.2,
      primitive_increment hb hx.1 hxy hy.2]
  have hbound := exponential_comparison hst hA hG hAs hAm hinc
  simpa [G, A] using hbound

end ExteriorFlow
