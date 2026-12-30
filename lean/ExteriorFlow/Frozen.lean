-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Bounds
public import ExteriorFlow.Gronwall

/-! # Frozen-background differential estimate implies the two-time energy budget -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma frozen_interval_integrable {f : ℝ → ℝ} {s t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable f volume s t := by
  constructor
  · exact hf.1.mono_set (fun _ hx => ⟨hs.trans_lt hx.1, hx.2⟩)
  · rw [Ioc_eq_empty_of_le hst]
    simp

lemma frozen_log_integral {s t K : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ => K / (1 + r)) volume s t ∧
    (∫ r in s..t, K / (1 + r)) =
      K * (Real.log (1 + t) - Real.log (1 + s)) := by
  have hne : ∀ r ∈ uIcc s t, 1 + r ≠ 0 := by
    rw [uIcc_of_le hst]
    intro r hr
    linarith [hr.1]
  have hc : ContinuousOn (fun r : ℝ => 1 + r) (uIcc s t) :=
    continuousOn_const.add continuousOn_id
  have hi : IntervalIntegrable (fun r : ℝ => K / (1 + r)) volume s t :=
    (continuousOn_const.div hc hne).intervalIntegrable
  refine ⟨hi, ?_⟩
  rw [mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => K * Real.log (1 + r)) ?_ hi
  intro r hr
  simpa only [← mul_div_assoc, mul_one] using
    (((hasDerivAt_id' r).const_add (1 : ℝ)).log (hne r hr)).const_mul K

private lemma frozen_integral_comparison {s t K : ℝ} {y d : ℝ → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hy : IntervalIntegrable y volume s t)
    (hd : IntervalIntegrable d volume s t)
    (h : ∀ᵐ r ∂volume.restrict (Ioo 0 t), y r ≤ 2 * d r + K / (1 + r)) :
    (∫ r in s..t, y r) ≤
      2 * (∫ r in s..t, d r) + K * (Real.log (1 + t) - Real.log (1 + s)) := by
  obtain ⟨hi, heq⟩ := frozen_log_integral (K := K) hs hst
  have h2d : IntervalIntegrable (fun r => 2 * d r) volume s t :=
    hd.const_mul 2
  have hv : IntervalIntegrable (fun r => 2 * d r + K / (1 + r)) volume s t :=
    h2d.add hi
  have hcmp : (∫ r in s..t, y r) ≤
      ∫ r in s..t, 2 * d r + K / (1 + r) := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
    apply integral_mono_ae hy.1 hv.1
    change ∀ᵐ r ∂volume.restrict (Ioc s t), y r ≤ 2 * d r + K / (1 + r)
    rw [ae_restrict_iff' measurableSet_Ioo] at h
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ t := by
      rw [ae_iff]
      refine measure_mono_null ?_ (show volume ({t} : Set ℝ) = 0 by simp)
      intro r hr
      change ¬ r ≠ t at hr
      exact not_not.mp hr
    filter_upwards [h, hne] with r hr hrt
    intro hrst
    exact hr ⟨hs.trans_lt hrst.1, lt_of_le_of_ne hrst.2 hrt⟩
  rw [intervalIntegral.integral_add h2d hi,
    intervalIntegral.integral_const_mul, heq] at hcmp
  exact hcmp

private lemma frozen_combine {K N M D Y A W L : ℝ}
    (hk : 0 < K) (hN : 0 ≤ N) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hA : A ≤ K)
    (hW : W ≤ 2 * N + K * L)
    (hG : M + D ≤ Real.exp A * (W + A))
    (hY : Y ≤ 2 * D + K * L) :
    M + Y ≤ (2 * Real.exp K * (2 + K) + K) * (N + 1 + L) := by
  have hW' : W + A ≤ (2 + K) * (N + 1 + L) := by
    nlinarith only [hW, hA, hL, mul_nonneg hk.le hN]
  have hG' : M + D ≤ Real.exp K * ((2 + K) * (N + 1 + L)) := by
    calc
      M + D ≤ Real.exp A * (W + A) := hG
      _ ≤ Real.exp A * ((2 + K) * (N + 1 + L)) :=
        mul_le_mul_of_nonneg_left hW' (Real.exp_pos A).le
      _ ≤ Real.exp K * ((2 + K) * (N + 1 + L)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA) (by positivity)
  calc
    M + Y ≤ 2 * (M + D) + K * L := by linarith only [hM, hY]
    _ ≤ 2 * (Real.exp K * ((2 + K) * (N + 1 + L))) + K * (N + 1 + L) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hG' (by norm_num))
        (mul_le_mul_of_nonneg_left (by linarith only [hN]) hk.le)
    _ = (2 * Real.exp K * (2 + K) + K) * (N + 1 + L) := by ring

theorem frozen_estimate {n y : ℝ → ℝ} {K : ℝ} (hr : Profiles n y) (hk : 0 < K)
    (hf : ∀ t ≥ 0, ∃ w d : ℝ → ℝ,
      w t = n t ∧ AbsolutelyContinuousOnInterval w 0 t ∧
      IntervalIntegrable d volume 0 t ∧ (∀ r ∈ Icc 0 t, 0 ≤ d r) ∧
      (∀ s ∈ Icc 0 t, w s ≤ 2 * n s + K * (Real.log (1+t) - Real.log (1+s))) ∧
      (∀ᵐ r ∂volume.restrict (Ioo 0 t), deriv w r + d r ≤ K / (1+t) * (w r + 1)) ∧
      (∀ᵐ r ∂volume.restrict (Ioo 0 t), y r ≤ 2 * d r + K / (1+r))) :
    ∃ C : ℝ, 0 < C ∧ EnergyBudget n y C := by
  refine ⟨2 * Real.exp K * (2 + K) + K, by positivity, ?_⟩
  intro t ht s hs
  obtain ⟨w, d, hwt, hw, hd, hd₀, hws, hdiff, hy⟩ := hf t ht
  have hs₀ : 0 ≤ s := hs.1
  have hst : s ≤ t := hs.2
  have hsub : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst, uIcc_of_le ht]
    exact Icc_subset_Icc hs₀ le_rfl
  have hw' : AbsolutelyContinuousOnInterval w s t := hw.mono hsub
  have hd' : IntervalIntegrable d volume s t :=
    frozen_interval_integrable hd hs₀ hst
  have hy' : IntervalIntegrable y volume s t :=
    frozen_interval_integrable (hr.locally_integrable t ht) hs₀ hst
  have ha : IntervalIntegrable (fun _ : ℝ => K / (1 + t)) volume s t :=
    intervalIntegrable_const
  have ha₀ : ∀ᵐ _r ∂volume.restrict (Ioo s t), 0 ≤ K / (1 + t) :=
    Eventually.of_forall (fun _ => by positivity)
  have hd₀' : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ d r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr'
    exact hd₀ r ⟨hs₀.trans hr'.1.le, hr'.2.le⟩
  have hdiff' : ∀ᵐ r ∂volume.restrict (Ioo s t),
      deriv w r + d r ≤ K / (1 + t) * w r + K / (1 + t) := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hdiff ⊢
    filter_upwards [hdiff] with r hr'
    intro hmem
    simpa only [mul_add, mul_one] using
      hr' ⟨hs₀.trans_lt hmem.1, hmem.2⟩
  have hG := gronwall_dissipation hst hw' ha ha hd' ha₀ ha₀ hd₀' hdiff'
  rw [hwt] at hG
  have hA : (∫ _r in s..t, K / (1 + t)) ≤ K := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ (by positivity : 0 < 1 + t)]
    calc
      (t - s) * K ≤ (1 + t) * K :=
        mul_le_mul_of_nonneg_right (by linarith only [hs₀]) hk.le
      _ = K * (1 + t) := mul_comm _ _
  have hL : 0 ≤ Real.log (1 + t) - Real.log (1 + s) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith only [hst]))
  have hY := frozen_integral_comparison hs₀ hst hy' hd' hy
  rw [add_sub_assoc (n s + 1) (Real.log (1 + t)) (Real.log (1 + s))]
  exact frozen_combine hk (hr.nonneg s hs₀) (hr.nonneg t ht) hL hA
    (hws s hs) hG hY

end ExteriorFlow
