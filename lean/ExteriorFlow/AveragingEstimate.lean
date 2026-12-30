-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Averaging the two-time energy estimate -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma avg_weight_pos {s : ℝ} (hs : 0 ≤ s) : 0 < weight s := by
  unfold weight
  exact Real.sqrt_pos.2 (by linarith)

private lemma avg_weight_zero : weight 0 = 1 := by
  simp [weight]

private lemma avg_weight_continuous : Continuous weight := by
  unfold weight
  fun_prop

private def avgSlope (s : ℝ) : ℝ := 1 / (2 * weight s)

private lemma avg_weight_deriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt weight (avgSlope s) s := by
  have ha : HasDerivAt (fun r : ℝ => 1 + r) 1 s :=
    (hasDerivAt_id' s).const_add 1
  have hne : 1 + s ≠ 0 := by linarith
  exact ha.sqrt hne

private lemma avg_slope_continuous (t : ℝ) :
    ContinuousOn avgSlope (Icc 0 t) := by
  unfold avgSlope
  apply continuousOn_const.div
  · exact continuousOn_const.mul avg_weight_continuous.continuousOn
  · intro s hs
    have hw := avg_weight_pos hs.1
    positivity

private lemma avg_slope_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable avgSlope volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact avg_slope_continuous t

private lemma avg_slope_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, avgSlope s) = weight t - 1 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt weight (avgSlope s) s := by
    rw [uIcc_of_le ht]
    exact fun s hs => avg_weight_deriv hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (avg_slope_integrable ht), avg_weight_zero]

private def avgProfile (a C t s : ℝ) : ℝ :=
  weight s * (a - C * (3 + Real.log (1 + t) - Real.log (1 + s)))

private def avgRate (a C t s : ℝ) : ℝ :=
  avgSlope s * (a - C * (1 + Real.log (1 + t) - Real.log (1 + s)))

private lemma avg_profile_deriv (a C t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (avgProfile a C t) (avgRate a C t s) s := by
  have ha : HasDerivAt (fun r : ℝ => 1 + r) 1 s :=
    (hasDerivAt_id' s).const_add 1
  have hne : 1 + s ≠ 0 := by linarith
  have hl : HasDerivAt (fun r : ℝ => Real.log (1 + r)) (1 / (1 + s)) s :=
    ha.log hne
  have hd := (avg_weight_deriv hs).mul
    (((hl.const_sub (3 + Real.log (1 + t))).const_mul C).const_sub a)
  have hw := avg_weight_pos hs
  have hsq : weight s ^ 2 = 1 + s := by
    unfold weight
    exact Real.sq_sqrt (by linarith)
  unfold avgProfile
  convert hd using 1
  dsimp only [avgRate, avgSlope]
  rw [← hsq]
  field_simp; ring

private lemma avg_rate_integrable (a C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (avgRate a C t) volume 0 t := by
  have ha : ContinuousOn (fun s : ℝ => 1 + s) (Icc 0 t) := by
    fun_prop
  have hl : ContinuousOn (fun s : ℝ => Real.log (1 + s)) (Icc 0 t) := by
    apply ha.log
    intro s hs
    linarith [hs.1]
  have hc : ContinuousOn
      (fun s : ℝ => 1 + Real.log (1 + t) - Real.log (1 + s)) (Icc 0 t) :=
    continuousOn_const.sub hl
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  unfold avgRate
  exact (avg_slope_continuous t).mul
    (continuousOn_const.sub (continuousOn_const.mul hc))

private lemma avg_rate_integral (a C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, avgRate a C t s) =
      avgProfile a C t t - avgProfile a C t 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (avgProfile a C t) (avgRate a C t s) s := by
    rw [uIcc_of_le ht]
    exact fun s hs => avg_profile_deriv a C t hs.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (avg_rate_integrable a C ht)

private lemma avg_triangle_integral {f y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hy : IntervalIntegrable y volume 0 t) :
    IntervalIntegrable (fun s => f s * (∫ r in s..t, y r)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, f s * (∫ r in s..t, y r)) =
        (∫ r in (0 : ℝ)..t, (∫ s in (0 : ℝ)..r, f s) * y r) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  have hfμ : Integrable f μ := hf.1
  have hyμ : Integrable y μ := hy.1
  let K : ℝ × ℝ → ℝ :=
    {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => f p.1 * y p.2)
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hprod : Integrable (fun p : ℝ × ℝ => f p.1 * y p.2) (μ.prod μ) := by
    exact hfμ.mul_prod hyμ
  have hK : Integrable K (μ.prod μ) := hprod.indicator hm
  have hmem : ∀ᵐ s ∂μ, s ∈ Ioc (0 : ℝ) t :=
    ae_restrict_mem measurableSet_Ioc
  have hleft :
      (fun s => ∫ r, K (s, r) ∂μ) =ᵐ[μ]
        (fun s => f s * (∫ r in s..t, y r)) := by
    filter_upwards [hmem] with s hs
    have heq : (fun r => K (s, r)) =
        (Ici s).indicator (fun r => f s * y r) := by
      funext r
      by_cases h : s ≤ r <;> simp [K, Set.indicator, h]
    have hi : Ici s ∩ Ioc (0 : ℝ) t = Icc s t := by
      ext r
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩,
        fun h => ⟨h.1, hs.1.trans_le h.1, h.2⟩⟩
    change (∫ r, K (s, r) ∂μ) = f s * (∫ r in s..t, y r)
    rw [heq, integral_indicator measurableSet_Ici]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ici, hi,
      integral_Icc_eq_integral_Ioc, integral_const_mul,
      intervalIntegral.integral_of_le hs.2]
  have hright :
      (fun r => ∫ s, K (s, r) ∂μ) =ᵐ[μ]
        (fun r => (∫ s in (0 : ℝ)..r, f s) * y r) := by
    filter_upwards [hmem] with r hr
    have heq : (fun s => K (s, r)) =
        (Iic r).indicator (fun s => f s * y r) := by
      funext s
      by_cases h : s ≤ r <;> simp [K, Set.indicator, h]
    have hi : Iic r ∩ Ioc (0 : ℝ) t = Ioc 0 r := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩,
        fun h => ⟨h.2, h.1, h.2.trans hr.2⟩⟩
    change (∫ s, K (s, r) ∂μ) = (∫ s in (0 : ℝ)..r, f s) * y r
    rw [heq, integral_indicator measurableSet_Iic]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Iic, hi,
      integral_mul_const, intervalIntegral.integral_of_le hr.1.le]
  constructor
  · have hL : Integrable (fun s => ∫ r, K (s, r) ∂μ) μ := by
      exact hK.integral_prod_left
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      (hL.congr hleft)
  · have hswap :
        (∫ s, ∫ r, K (s, r) ∂μ ∂μ) =
          (∫ r, ∫ s, K (s, r) ∂μ ∂μ) :=
      integral_integral_swap (f := fun s r => K (s, r)) hK
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact (integral_congr_ae hleft).symm.trans
      (hswap.trans (integral_congr_ae hright))

private lemma avg_weighted_tail {y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hy : IntervalIntegrable y volume 0 t) :
    IntervalIntegrable (fun s => avgSlope s * (∫ r in s..t, y r)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, avgSlope s * (∫ r in s..t, y r)) =
        (∫ r in (0 : ℝ)..t, weight r * y r) - (∫ r in (0 : ℝ)..t, y r) := by
  obtain ⟨hi, heq⟩ := avg_triangle_integral ht (avg_slope_integrable ht) hy
  have hwy : IntervalIntegrable (fun r => weight r * y r) volume 0 t := by
    exact hy.continuousOn_mul avg_weight_continuous.continuousOn
  refine ⟨hi, ?_⟩
  rw [heq, ← intervalIntegral.integral_sub hwy hy]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  change (∫ s in (0 : ℝ)..r, avgSlope s) * y r = weight r * y r - y r
  rw [avg_slope_integral hr.1, sub_mul, one_mul]

theorem energy_to_average {n y : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hn : ContinuousOn n (Icc 0 t))
    (hy : IntervalIntegrable y volume 0 t)
    (he : ∀ s ∈ Icc 0 t, n t + (∫ r in s..t, y r) ≤
      C * (n s + 1 + Real.log (1 + t) - Real.log (1 + s))) :
    n t + diss y t ≤ C * (3 + n 0 / weight t + past n t / 2) := by
  have hrate := avg_rate_integrable (n t) C ht
  obtain ⟨htail, htail_eq⟩ := avg_weighted_tail ht hy
  have hnI : IntervalIntegrable
      (fun s => C / 2 * (n s / weight s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul
      (hn.div avg_weight_continuous.continuousOn
        (fun s hs => (avg_weight_pos hs.1).ne'))
  have hcomp :
      (∫ s in (0 : ℝ)..t,
        avgRate (n t) C t s + avgSlope s * (∫ r in s..t, y r)) ≤
      (∫ s in (0 : ℝ)..t, C / 2 * (n s / weight s)) := by
    apply intervalIntegral.integral_mono_on ht (hrate.add htail) hnI
    intro s hs
    have hw := avg_weight_pos hs.1
    have hsl : 0 ≤ avgSlope s := by
      unfold avgSlope
      positivity
    change avgRate (n t) C t s + avgSlope s * (∫ r in s..t, y r) ≤
      C / 2 * (n s / weight s)
    calc
      _ = avgSlope s * (n t + (∫ r in s..t, y r) -
          C * (1 + Real.log (1 + t) - Real.log (1 + s))) := by
        unfold avgRate
        ring
      _ ≤ avgSlope s * (C * n s) := by
        apply mul_le_mul_of_nonneg_left _ hsl
        linear_combination he s hs
      _ = C / 2 * (n s / weight s) := by
        unfold avgSlope
        field_simp
  rw [intervalIntegral.integral_add hrate htail,
    avg_rate_integral (n t) C ht, htail_eq,
    intervalIntegral.integral_const_mul] at hcomp
  have he0 := he 0 ⟨le_rfl, ht⟩
  simp only [avgProfile, avg_weight_zero, add_zero, Real.log_one,
    sub_zero, one_mul] at hcomp he0
  have hw := avg_weight_pos ht
  have hd : diss y t * weight t =
      (∫ r in (0 : ℝ)..t, weight r * y r) := by
    unfold diss
    exact div_mul_cancel₀ _ hw.ne'
  have hp : past n t / 2 * weight t =
      (∫ r in (0 : ℝ)..t, n r / weight r) / 2 := by
    unfold past
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hw.ne']
  apply (mul_le_mul_iff_of_pos_right hw).mp
  rw [add_mul, hd, mul_assoc C, add_mul, hp, add_mul,
    div_mul_cancel₀ _ hw.ne']
  linear_combination hcomp + he0 + 2 * hC

end ExteriorFlow
