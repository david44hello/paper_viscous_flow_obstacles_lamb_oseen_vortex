-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Decay of the Duhamel convolution -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private def rootKernel (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

private lemma rootKernel_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, rootKernel x) = 2 * (Real.sqrt b - Real.sqrt a) := by
  calc
    _ = (∫ x in a..b, x ^ (-(1 / 2 : ℝ))) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      change (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ))
      rw [Real.rpow_neg (ha.trans hx.1), Real.sqrt_eq_rpow]
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      ring

private lemma reflected_rootKernel_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, rootKernel (t - r)) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (f := rootKernel),
    sub_self, sub_zero, rootKernel_integral le_rfl ht, Real.sqrt_zero, sub_zero]

private lemma intervalIntegrable_of_integral_pos {g : ℝ → ℝ} {a b : ℝ}
    (h : 0 < ∫ x in a..b, g x) :
    IntervalIntegrable g volume a b := by
  by_contra hn
  exact h.ne' (intervalIntegral.integral_undef hn)

private lemma rootKernel_integrable {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable rootKernel volume 0 t := by
  apply intervalIntegrable_of_integral_pos
  rw [rootKernel_integral le_rfl ht.le, Real.sqrt_zero, sub_zero]
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 ht)

private lemma reflected_rootKernel_integrable {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun r => rootKernel (t - r)) volume 0 t := by
  apply intervalIntegrable_of_integral_pos
  rw [reflected_rootKernel_integral ht.le]
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 ht)

private lemma integral_le_nonneg_majorant {g k : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hk : IntervalIntegrable k volume a b)
    (hg : ∀ r ∈ Icc a b, 0 ≤ g r)
    (h : ∀ r ∈ Icc a b, g r ≤ k r) :
    (∫ r in a..b, g r) ≤ ∫ r in a..b, k r := by
  by_cases hi : IntervalIntegrable g volume a b
  · exact intervalIntegral.integral_mono_on hab hi hk h
  · rw [intervalIntegral.integral_undef hi]
    exact intervalIntegral.integral_nonneg hab
      (fun r hr => (hg r hr).trans (h r hr))

private lemma convolution_mass_bound {f : ℝ → ℝ} {S t δ : ℝ}
    (hS : 0 < S) (hSt : S ≤ t) (hδ : 0 ≤ δ)
    (hiS : IntervalIntegrable f volume 0 S)
    (hit : IntervalIntegrable f volume 0 t)
    (hsmall : ∀ r ≥ S, Real.sqrt r * f r ≤ δ) :
    (∫ r in (0 : ℝ)..t, f r) ≤
      (∫ r in (0 : ℝ)..S, f r) + 2 * δ * Real.sqrt t := by
  have ht : 0 < t := lt_of_lt_of_le hS hSt
  have hfSt : IntervalIntegrable f volume S t :=
    hiS.symm.trans hit
  have hkSt : IntervalIntegrable rootKernel volume S t :=
    (rootKernel_integrable hS).symm.trans (rootKernel_integrable ht)
  have hmono : (∫ r in S..t, f r) ≤ ∫ r in S..t, δ * rootKernel r := by
    apply intervalIntegral.integral_mono_on hSt hfSt (hkSt.const_mul δ)
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hS hr.1
    rw [rootKernel, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hr0), mul_comm]
    exact hsmall r hr.1
  rw [intervalIntegral.integral_const_mul, rootKernel_integral hS.le hSt] at hmono
  rw [← intervalIntegral.integral_add_adjacent_intervals hiS hfSt]
  linarith [mul_nonneg hδ (Real.sqrt_nonneg S)]

private lemma convolution_factor_bound {t x a b : ℝ}
    (ht : 0 < t) (hx : t ≤ 2 * x) (ha : 0 ≤ a)
    (hb : Real.sqrt x * a ≤ b) :
    a ≤ 2 / Real.sqrt t * b := by
  have hx0 : 0 ≤ x := by linarith
  have hs : Real.sqrt t ≤ 2 * Real.sqrt x := by
    calc
      Real.sqrt t ≤ Real.sqrt ((2 * Real.sqrt x) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt hx0]
      _ = 2 * Real.sqrt x := Real.sqrt_sq (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 ht)]
  linarith [mul_le_mul_of_nonneg_right hs ha]

private lemma convolution_pointwise_bound {f : ℝ → ℝ} {S t δ r : ℝ}
    (ht : 0 < t) (hSt : 2 * S ≤ t) (hδ : 0 ≤ δ)
    (hfr : 0 ≤ f r)
    (hsmall : ∀ x ≥ S, Real.sqrt x * f x ≤ δ) :
    f r / Real.sqrt (t - r) ≤
      2 / Real.sqrt t * f r +
        (2 / Real.sqrt t * δ) * rootKernel (t - r) := by
  rcases le_total (2 * r) t with hr | hr
  · have hs : 0 < Real.sqrt (t - r) := Real.sqrt_pos.2 (by linarith)
    calc
      f r / Real.sqrt (t - r) ≤ 2 / Real.sqrt t * f r := by
        apply convolution_factor_bound (x := t - r) ht (by linarith)
          (div_nonneg hfr hs.le)
        exact le_of_eq (by rw [mul_comm, div_mul_cancel₀ _ hs.ne'])
      _ ≤ _ := le_add_of_nonneg_right (by unfold rootKernel; positivity)
  · have hfr' : f r ≤ 2 / Real.sqrt t * δ :=
      convolution_factor_bound ht hr hfr (hsmall r (by linarith))
    calc
      f r / Real.sqrt (t - r) ≤
          (2 / Real.sqrt t * δ) * rootKernel (t - r) := by
        rw [rootKernel, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hfr' (Real.sqrt_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private lemma convolution_upper_bound {f : ℝ → ℝ} {S t δ : ℝ}
    (hp : ∀ r ≥ 0, 0 ≤ f r)
    (hi : ∀ u ≥ 0, IntervalIntegrable f volume 0 u)
    (hS : 0 < S) (hSt : 2 * S ≤ t) (hδ : 0 ≤ δ)
    (hsmall : ∀ r ≥ S, Real.sqrt r * f r ≤ δ) :
    (∫ r in (0 : ℝ)..t, f r / Real.sqrt (t - r)) ≤
      2 * (∫ r in (0 : ℝ)..S, f r) / Real.sqrt t + 8 * δ := by
  have ht : 0 < t := by linarith
  have hit := hi t ht.le
  have hmass := convolution_mass_bound hS (show S ≤ t by linarith) hδ
    (hi S hS.le) hit hsmall
  have hg := hit.const_mul (2 / Real.sqrt t)
  have hk := (reflected_rootKernel_integrable ht).const_mul
    (2 / Real.sqrt t * δ)
  have hmono :
      (∫ r in (0 : ℝ)..t, f r / Real.sqrt (t - r)) ≤
        ∫ r in (0 : ℝ)..t, (2 / Real.sqrt t * f r +
          (2 / Real.sqrt t * δ) * rootKernel (t - r)) := by
    apply integral_le_nonneg_majorant ht.le (hg.add hk)
    · intro r hr
      exact div_nonneg (hp r hr.1) (Real.sqrt_nonneg _)
    · intro r hr
      exact convolution_pointwise_bound ht hSt hδ (hp r hr.1) hsmall
  rw [intervalIntegral.integral_add hg hk,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    reflected_rootKernel_integral ht.le] at hmono
  have hc : 0 ≤ 2 / Real.sqrt t := by positivity
  calc
    _ ≤ _ := hmono
    _ ≤ 2 / Real.sqrt t *
          ((∫ r in (0 : ℝ)..S, f r) + 2 * δ * Real.sqrt t) +
          (2 / Real.sqrt t * δ) * (2 * Real.sqrt t) :=
      add_le_add (mul_le_mul_of_nonneg_left hmass hc) le_rfl
    _ = _ := by
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      field_simp
      ring

theorem convolution_tendsto {f : ℝ → ℝ}
    (hp : ∀ r ≥ 0, 0 ≤ f r)
    (hi : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (hf : Tendsto (fun r => Real.sqrt r * f r) atTop (𝓝 0)) :
    Tendsto (fun t => ∫ r in (0 : ℝ)..t, f r / Real.sqrt (t - r)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 16
  have hδ : 0 < δ := by unfold δ; positivity
  have hev : ∀ᶠ r : ℝ in atTop, Real.sqrt r * f r < δ :=
    hf.eventually (show ∀ᶠ y in 𝓝 (0 : ℝ), y < δ from Iio_mem_nhds hδ)
  obtain ⟨s, hs⟩ := eventually_atTop.1 hev
  let S := max 1 s
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsmall : ∀ r ≥ S, Real.sqrt r * f r ≤ δ := by
    intro r hr
    exact (hs r ((le_max_right 1 s).trans hr)).le
  let C := ∫ r in (0 : ℝ)..S, f r
  have hlim : Tendsto (fun t : ℝ => 2 * C / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have herr : ∀ᶠ t : ℝ in atTop, 2 * C / Real.sqrt t < ε / 2 :=
    hlim.eventually
      (show ∀ᶠ y in 𝓝 (0 : ℝ), y < ε / 2 from Iio_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop (2 * S), herr] with t ht hC
  have ht0 : 0 ≤ t := by linarith
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..t, f r / Real.sqrt (t - r) := by
    apply intervalIntegral.integral_nonneg ht0
    intro r hr
    exact div_nonneg (hp r hr.1) (Real.sqrt_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  refine lt_of_le_of_lt (convolution_upper_bound hp hi hS ht hδ.le hsmall) ?_
  change 2 * C / Real.sqrt t + 8 * δ < ε
  unfold δ
  linarith

end ExteriorFlow
