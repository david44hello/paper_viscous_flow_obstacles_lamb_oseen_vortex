-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Compactly supported error of the Lamb–Oseen cutoff -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma cutoff_sqrt_one_le {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ Real.sqrt t := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht

private lemma cutoff_sqrt_mul_div {t K : ℝ} (ht : 1 ≤ t) :
    Real.sqrt t * (K / t) = K / Real.sqrt t := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  apply (eq_div_iff hs.ne').2
  calc
    Real.sqrt t * (K / t) * Real.sqrt t =
        (K / t) * (Real.sqrt t) ^ 2 := by ring
    _ = K := by rw [Real.sq_sqrt ht0.le, div_mul_cancel₀ _ ht0.ne']

private lemma cutoff_tendsto (K : ℝ) :
    Tendsto (fun t : ℝ => K / Real.sqrt t) atTop (𝓝 0) := by
  have hK : Tendsto (fun _ : ℝ => K) atTop (𝓝 K) :=
    tendsto_const_nhds
  exact hK.div_atTop Real.tendsto_sqrt_atTop

theorem compact_error {a b : ℝ → ℝ} {K : ℝ} (_hk : 0 ≤ K)
    (ha : ∀ t ≥ 1, 0 ≤ a t) (hb : ∀ t ≥ 1, 0 ≤ b t)
    (h : ∀ t ≥ 1, a t + b t ≤ K / t) :
    Tendsto (fun t => a t + Real.sqrt t * b t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (cutoff_tendsto K) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact add_nonneg (ha t ht)
      (mul_nonneg (Real.sqrt_nonneg t) (hb t ht))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hs := cutoff_sqrt_one_le ht
    calc
      a t + Real.sqrt t * b t ≤ Real.sqrt t * (a t + b t) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) (ha t ht)]
      _ ≤ Real.sqrt t * (K / t) :=
        mul_le_mul_of_nonneg_left (h t ht) (Real.sqrt_nonneg t)
      _ = K / Real.sqrt t := cutoff_sqrt_mul_div ht

private lemma scaled_power {t : ℝ} (p : ℝ) (ht : 0 ≤ t) :
    t ^ ((1 : ℝ) / 2 - 1 / p) = (Real.sqrt t) ^ (1 - 2 / p) := by
  rw [show (1 : ℝ) / 2 - 1 / p = 1 / 2 * (1 - 2 / p) by ring,
    Real.rpow_mul ht, Real.sqrt_eq_rpow]

private lemma scaled_pointwise {t K u y q : ℝ}
    (ht : 1 ≤ t) (hk : 0 ≤ K) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hsmall : Real.sqrt t * y ≤ 1) :
    (Real.sqrt t) ^ q * (K * (u * y ^ q) + K / t) ≤
      K * u + K / Real.sqrt t := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have hs : 1 ≤ Real.sqrt t := cutoff_sqrt_one_le ht
  have hpow : (Real.sqrt t * y) ^ q ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg t) hy) hsmall hq0
  have hs_pow : (Real.sqrt t) ^ q ≤ Real.sqrt t := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hs hq1
  calc
    (Real.sqrt t) ^ q * (K * (u * y ^ q) + K / t) =
        K * u * (Real.sqrt t * y) ^ q +
          (Real.sqrt t) ^ q * (K / t) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg t) hy]
      ring
    _ ≤ K * u * 1 + Real.sqrt t * (K / t) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg hk hu))
        (mul_le_mul_of_nonneg_right hs_pow (div_nonneg hk ht0))
    _ = K * u + K / Real.sqrt t := by
      rw [mul_one, cutoff_sqrt_mul_div ht]

theorem scaled_interpolation {p K : ℝ} (hp : 2 ≤ p) (hk : 0 ≤ K)
    {v g w : ℝ → ℝ} (hv : ∀ t ≥ 1, 0 ≤ v t) (hg : ∀ t ≥ 1, 0 ≤ g t)
    (hw : ∀ t ≥ 1, 0 ≤ w t)
    (h : ∀ t ≥ 1, w t ≤ K * (v t ^ (2 / p) * g t ^ (1 - 2 / p)) + K / t)
    (hv0 : Tendsto v atTop (𝓝 0))
    (hg0 : Tendsto (fun t => Real.sqrt t * g t) atTop (𝓝 0)) :
    Tendsto (fun t => t ^ ((1:ℝ)/2 - 1/p) * w t) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 2 / p := by positivity
  have hq0 : 0 ≤ 1 - 2 / p :=
    sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have hq1 : 1 - 2 / p ≤ 1 := sub_le_self _ hr.le
  have hvpow : Tendsto (fun t => v t ^ (2 / p)) atTop (𝓝 0) := by
    have hlim :
        Tendsto (fun t => v t ^ (2 / p)) atTop
          (𝓝 ((0 : ℝ) ^ (2 / p))) :=
      hv0.rpow_const (Or.inr hr.le)
    rw [Real.zero_rpow hr.ne'] at hlim
    exact hlim
  have hK : Tendsto (fun _ : ℝ => K) atTop (𝓝 K) :=
    tendsto_const_nhds
  have hupper :
      Tendsto (fun t => K * v t ^ (2 / p) + K / Real.sqrt t)
        atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (hK.mul hvpow).add (cutoff_tendsto K)
  have hsmall : ∀ᶠ t in atTop, Real.sqrt t * g t < 1 :=
    hg0.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg
      (Real.rpow_nonneg (le_trans zero_le_one ht) _) (hw t ht)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with t ht htg
    have ht0 : 0 ≤ t := le_trans zero_le_one ht
    rw [scaled_power p ht0]
    exact (mul_le_mul_of_nonneg_left (h t ht)
      (Real.rpow_nonneg (Real.sqrt_nonneg t) (1 - 2 / p))).trans
      (scaled_pointwise ht hk (Real.rpow_nonneg (hv t ht) (2 / p))
        (hg t ht) hq0 hq1 htg.le)

end ExteriorFlow
