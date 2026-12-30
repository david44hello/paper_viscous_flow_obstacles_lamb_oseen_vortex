-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Integrated forcing bound in the low-frequency pairing -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma forcing_tail_bound {f : ℝ → ℝ} {C t : ℝ}
    (ht : 1 ≤ t)
    (hi : IntervalIntegrable f volume 1 t)
    (hb : ∀ r ≥ 1, Real.sqrt r * f r ≤ C) :
    (∫ r in (1 : ℝ)..t, f r) ≤ 2 * C * Real.sqrt t - 2 * C := by
  have hpos : ∀ r ∈ uIcc (1 : ℝ) t, 0 < r := by
    intro r hr
    rw [uIcc_of_le ht] at hr
    exact lt_of_lt_of_le zero_lt_one hr.1
  have hcont : ContinuousOn (fun r : ℝ => C / Real.sqrt r) (uIcc 1 t) := by
    refine continuousOn_const.div Real.continuous_sqrt.continuousOn ?_
    intro r hr
    exact (Real.sqrt_pos.mpr (hpos r hr)).ne'
  have hint : IntervalIntegrable (fun r : ℝ => C / Real.sqrt r) volume 1 t :=
    hcont.intervalIntegrable
  have heval : (∫ r in (1 : ℝ)..t, C / Real.sqrt r) =
      2 * C * Real.sqrt t - 2 * C * Real.sqrt 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => 2 * C * Real.sqrt r) ?_ hint
    intro r hr
    have hr0 : 0 < r := hpos r hr
    have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    convert (Real.hasDerivAt_sqrt hr0.ne').const_mul (2 * C) using 1
    field_simp [hs]
  have hle : (∫ r in (1 : ℝ)..t, f r) ≤
      ∫ r in (1 : ℝ)..t, C / Real.sqrt r := by
    refine intervalIntegral.integral_mono_on ht hi hint ?_
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hr0)).mpr
    rw [mul_comm]
    exact hb r hr.1
  rw [heval, Real.sqrt_one, mul_one] at hle
  exact hle

theorem forcing_integral_bound {f : ℝ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hi : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (hp : ∀ r ≥ 0, 0 ≤ f r)
    (hb : ∀ r ≥ 1, Real.sqrt r * f r ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 1, (∫ r in (0 : ℝ)..t, f r) ≤ K * Real.sqrt t := by
  have hzero : 0 ≤ (∫ r in (0 : ℝ)..1, f r) := by
    exact intervalIntegral.integral_nonneg zero_le_one (fun r hr => hp r hr.1)
  refine ⟨(∫ r in (0 : ℝ)..1, f r) + 2 * C + 1, by linarith, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h01 := hi 1 zero_le_one
  have h1t : IntervalIntegrable f volume 1 t :=
    h01.symm.trans (hi t ht0)
  have htail := forcing_tail_bound ht h1t hb
  have hs : 1 ≤ Real.sqrt t := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht
  rw [← intervalIntegral.integral_add_adjacent_intervals h01 h1t]
  nlinarith [mul_le_mul_of_nonneg_left hs hzero]

theorem dual_estimate {f : ℝ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hi : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (hp : ∀ r ≥ 0, 0 ≤ f r)
    (hb : ∀ r ≥ 1, Real.sqrt r * f r ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 1, ∀ (a b G : ℝ) (g : ℝ → ℝ),
      0 ≤ G → IntervalIntegrable g volume 0 t →
      (∀ᵐ r ∂volume.restrict (Ioo 0 t), |g r| ≤ f r * G) →
      a = b + (∫ r in (0 : ℝ)..t, g r) →
      |a| ≤ |b| + K * Real.sqrt t * G := by
  obtain ⟨K, hK, hbound⟩ := forcing_integral_bound hc hi hp hb
  refine ⟨K, hK, ?_⟩
  intro t ht a b G g hG hg hmajor hab
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hrestrict : volume.restrict (Ioo (0 : ℝ) t) =
      volume.restrict (Ioc (0 : ℝ) t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hrestrict] at hmajor
  have hgi : Integrable g (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hg
  have hfi : Integrable f (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp (hi t ht0)
  have hestimate : |(∫ r in (0 : ℝ)..t, g r)| ≤
      (∫ r in (0 : ℝ)..t, f r) * G := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    calc
      |∫ r in Ioc 0 t, g r| ≤ ∫ r in Ioc 0 t, |g r| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 t)) g)
      _ ≤ ∫ r in Ioc 0 t, f r * G :=
        integral_mono_ae hgi.abs (hfi.mul_const G) hmajor
      _ = (∫ r in Ioc 0 t, f r) * G := by
        rw [integral_mul_const]
  rw [hab]
  calc
    |b + (∫ r in (0 : ℝ)..t, g r)| ≤
        |b| + |(∫ r in (0 : ℝ)..t, g r)| := abs_add_le _ _
    _ ≤ |b| + (∫ r in (0 : ℝ)..t, f r) * G :=
      add_le_add le_rfl hestimate
    _ ≤ |b| + K * Real.sqrt t * G :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (hbound t ht) hG)

end ExteriorFlow
