-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Cauchy–Schwarz for the spectral projection -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem wc_weight_pos {r : ℝ} (hr : 0 ≤ r) : 0 < weight r := by
  unfold weight
  exact Real.sqrt_pos.2 (by linarith)

private theorem wc_weight_cont : Continuous weight := by
  unfold weight
  fun_prop

private theorem wc_inv_integral {t : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable (fun r => 1 / weight r) volume 0 t) :
    (∫ r in (0 : ℝ)..t, 1 / weight r) ≤ 2 * weight t := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => 2 * weight x) (1 / weight r) r := by
    intro r hr
    rw [uIcc_of_le ht] at hr
    have hr' : 0 < 1 + r := by linarith [hr.1]
    have hd₁ : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
      exact (hasDerivAt_id' r).const_add (1 : ℝ)
    have hd₂ := (hd₁.sqrt hr'.ne').const_mul (2 : ℝ)
    have hval : (1 : ℝ) / weight r =
        2 * (1 / (2 * Real.sqrt (1 + r))) := by
      unfold weight
      have hs : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.2 hr'
      field_simp
    rw [hval]
    exact hd₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  exact sub_le_self _ (mul_nonneg (by norm_num) (wc_weight_pos le_rfl).le)

private theorem wc_young {n y w : ℝ} (hn : 0 ≤ n) (hy : 0 ≤ y)
    (hw : 0 < w) (a : ℝ) :
    2 * a * (Real.sqrt n * (Real.sqrt y + 1 / w)) ≤
      n / w + a ^ 2 * (2 * (w * y) + 2 * (1 / w)) := by
  apply (mul_le_mul_iff_of_pos_right hw).mp
  simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hw.ne']
  have hyy : a ^ 2 * w ^ 2 * (Real.sqrt y) ^ 2 =
      a ^ 2 * w ^ 2 * y := by
    rw [Real.sq_sqrt hy]
  nlinarith only [Real.sq_sqrt hn, hyy,
    sq_nonneg (Real.sqrt n - a * (w * Real.sqrt y + 1)),
    sq_nonneg (a * (w * Real.sqrt y - 1))]

private theorem wc_integrate {f p q u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hp : IntervalIntegrable p volume 0 t)
    (hq : IntervalIntegrable q volume 0 t)
    (hu : IntervalIntegrable u volume 0 t)
    (a : ℝ)
    (hle : ∀ r ∈ Icc 0 t,
      2 * a * f r ≤ p r + a ^ 2 * (2 * q r + 2 * u r)) :
    2 * a * (∫ r in (0 : ℝ)..t, f r) ≤
      (∫ r in (0 : ℝ)..t, p r) +
        a ^ 2 * (2 * (∫ r in (0 : ℝ)..t, q r) +
          2 * (∫ r in (0 : ℝ)..t, u r)) := by
  have hq₂ := hq.const_mul (2 : ℝ)
  have hu₂ := hu.const_mul (2 : ℝ)
  have hb := (hq₂.add hu₂).const_mul (a ^ 2)
  have h := intervalIntegral.integral_mono_on ht
    (hf.const_mul (2 * a)) (hp.add hb) hle
  rw [intervalIntegral.integral_add hp hb,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hq₂ hu₂,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  exact h

private theorem wc_optimize {F A B C W : ℝ} (hW : 0 < W)
    (hB : 0 ≤ B) (hC : C ≤ 2 * W)
    (bound : ∀ a : ℝ, 2 * a * F ≤ A + a ^ 2 * (2 * B + 2 * C)) :
    (F / W) ^ 2 ≤ 4 * (A / W) * (1 + B / W) := by
  let D := 4 * (W + B)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hle : 2 * B + 2 * C ≤ D := by
    dsimp [D]
    linarith
  let a := F / D
  have ha : a * D = F := div_mul_cancel₀ _ hD.ne'
  have h : 2 * a * F ≤ A + a ^ 2 * D :=
    (bound a).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hle (sq_nonneg a)))
  have hsq : F ^ 2 ≤ A * D := by
    calc
      F ^ 2 = (2 * a * F - a ^ 2 * D) * D := by
        rw [← ha]
        ring
      _ ≤ A * D := mul_le_mul_of_nonneg_right (by linarith only [h]) hD.le
  rw [div_pow]
  calc
    F ^ 2 / W ^ 2 ≤ A * D / W ^ 2 :=
      div_le_div_of_nonneg_right hsq (sq_nonneg W)
    _ = 4 * (A / W) * (1 + B / W) := by
      dsimp [D]
      field_simp

theorem weighted_cauchy {n y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hn : ∀ r ≥ 0, 0 ≤ n r) (hy : ∀ r ≥ 0, 0 ≤ y r)
    (hni : ContinuousOn n (Icc 0 t)) (hyi : IntervalIntegrable y volume 0 t) :
    ((∫ r in (0 : ℝ)..t, Real.sqrt (n r) * (Real.sqrt (y r) + 1 / weight r)) / weight t) ^ 2
      ≤ 4 * past n t * (1 + diss y t) := by
  have hwt : 0 < weight t := wc_weight_pos ht
  have hwc : ContinuousOn weight (uIcc 0 t) :=
    wc_weight_cont.continuousOn
  have hw0 : ∀ r ∈ uIcc (0 : ℝ) t, weight r ≠ 0 := by
    intro r hr
    rw [uIcc_of_le ht] at hr
    exact (wc_weight_pos hr.1).ne'
  have hnc : ContinuousOn n (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact hni
  have h1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (uIcc 0 t) :=
    continuousOn_const
  have hp : IntervalIntegrable (fun r => n r / weight r) volume 0 t :=
    (hnc.div hwc hw0).intervalIntegrable
  have hq : IntervalIntegrable (fun r => weight r * y r) volume 0 t := by
    simpa only [mul_comm] using hyi.mul_continuousOn hwc
  have hu : IntervalIntegrable (fun r => 1 / weight r) volume 0 t :=
    (h1.div hwc hw0).intervalIntegrable
  have hA : 0 ≤ ∫ r in (0 : ℝ)..t, n r / weight r := by
    apply intervalIntegral.integral_nonneg ht
    intro r hr
    exact div_nonneg (hn r hr.1) (wc_weight_pos hr.1).le
  have hB : 0 ≤ ∫ r in (0 : ℝ)..t, weight r * y r := by
    apply intervalIntegral.integral_nonneg ht
    intro r hr
    exact mul_nonneg (wc_weight_pos hr.1).le (hy r hr.1)
  let f : ℝ → ℝ := fun r =>
    Real.sqrt (n r) * (Real.sqrt (y r) + 1 / weight r)
  unfold past diss
  change ((∫ r in (0 : ℝ)..t, f r) / weight t) ^ 2 ≤ _
  by_cases hf : IntervalIntegrable f volume 0 t
  · refine wc_optimize hwt hB (wc_inv_integral ht hu) ?_
    intro a
    refine wc_integrate ht hf hp hq hu a ?_
    intro r hr
    exact wc_young (hn r hr.1) (hy r hr.1) (wc_weight_pos hr.1) a
  · have hz : (∫ r in (0 : ℝ)..t, f r) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.integral_undef
      intro h
      exact hf ⟨h, by simp [Ioc_eq_empty_of_le ht]⟩
    rw [hz, zero_div, sq, zero_mul]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (div_nonneg hA hwt.le))
      (add_nonneg zero_le_one (div_nonneg hB hwt.le))

end ExteriorFlow
