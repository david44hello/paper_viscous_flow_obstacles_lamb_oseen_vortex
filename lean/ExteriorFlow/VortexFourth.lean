-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Forcing

/-! # Continuity of the truncated vortex in the fourth norm -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma size_pow_integral (Ω : Region) (f : Field) (n : ℕ) (hn : 0 < n)
    (hf : MemLp f (n : ENNReal) (volume.restrict Ω)) :
    size Ω (n : ℝ) f ^ n = (∫ x in Ω, ‖f x‖ ^ n) ∧
      Integrable (fun x => ‖f x‖ ^ n) (volume.restrict Ω) := by
  constructor
  · have hI : 0 ≤ ∫ x in Ω, ‖f x‖ ^ n :=
      integral_nonneg (fun x => pow_nonneg (norm_nonneg _) _)
    unfold size
    rw [ENNReal.ofReal_natCast, lpNorm_eq_integral_norm_rpow_toReal]
    · simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hI,
        inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
    all_goals
      first
      | exact hf.aestronglyMeasurable
      | positivity
      | simp
  · apply MemLp.integrable_norm_pow <;> first | exact hf | omega

private lemma fourth_le_second {Ω : Region} {f : Field} {C : ℝ}
    (h2 : MemLp f 2 (volume.restrict Ω))
    (h4 : MemLp f 4 (volume.restrict Ω))
    (hC : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ C) :
    size Ω 4 f ^ 4 ≤ C ^ 2 * size Ω 2 f ^ 2 := by
  obtain ⟨heq2, hi2⟩ :=
    size_pow_integral Ω f 2 (by decide) (by simpa using h2)
  obtain ⟨heq4, hi4⟩ :=
    size_pow_integral Ω f 4 (by decide) (by simpa using h4)
  norm_num at heq2 heq4
  rw [heq4, heq2, ← integral_const_mul]
  refine integral_mono_ae hi4 (hi2.const_mul (C ^ 2)) ?_
  filter_upwards [hC] with x hx
  calc
    ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 := by ring
    _ ≤ C ^ 2 * ‖f x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)

private lemma truncated_uniform_bound {Ω : Region} {χ : Plane → ℝ} {A t : ℝ}
    (ht : 0 ≤ t) (ha : VortexEstimates Ω χ A) :
    ∀ᵐ x ∂volume.restrict Ω, ‖truncated χ t x‖ ≤ A := by
  have hw : 1 ≤ weight t := by
    simpa only [weight, Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t by linarith)
  filter_upwards [ha.uniform t ht] with x hx
  exact hx.trans (div_le_self ha.positive.le hw)

private lemma truncated_fourth_ordered {Ω : Region} {χ : Plane → ℝ}
    {A s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ha : VortexEstimates Ω χ A) :
    size Ω 4 (truncated χ s - truncated χ t) ^ 4 ≤
      (2 * A) ^ 2 * (A * |Real.log (1 + t) - Real.log (1 + s)|) := by
  have ht := hs.trans hst
  obtain ⟨h2, hb⟩ := ha.difference t ht s ⟨hs, hst⟩
  have h4 := (ha.local_fourth s hs).1.sub (ha.local_fourth t ht).1
  have hu : ∀ᵐ x ∂volume.restrict Ω,
      ‖(truncated χ s - truncated χ t) x‖ ≤ 2 * A := by
    filter_upwards [truncated_uniform_bound hs ha, truncated_uniform_bound ht ha]
      with x hxs hxt
    rw [Pi.sub_apply, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hxs hxt)
  calc
    size Ω 4 (truncated χ s - truncated χ t) ^ 4 ≤
        (2 * A) ^ 2 * size Ω 2 (truncated χ s - truncated χ t) ^ 2 :=
      fourth_le_second h2 h4 hu
    _ ≤ (2 * A) ^ 2 * (A * |Real.log (1 + t) - Real.log (1 + s)|) :=
      mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha.positive.le))
        (sq_nonneg _)

private lemma truncated_fourth_bound {Ω : Region} {χ : Plane → ℝ}
    {A s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : VortexEstimates Ω χ A) :
    size Ω 4 (truncated χ s - truncated χ t) ^ 4 ≤
      (2 * A) ^ 2 * (A * |Real.log (1 + t) - Real.log (1 + s)|) := by
  rcases le_total s t with hst | hts
  · exact truncated_fourth_ordered hs hst ha
  · have hb := truncated_fourth_ordered ht hts ha
    unfold size at hb ⊢
    rw [lpNorm_sub_comm, abs_sub_comm]
    exact hb

theorem background_fourth_small {Ω : Region} {χ : Plane → ℝ} {A t : ℝ}
    (ht : 0 < t) (ha : VortexEstimates Ω χ A) :
    Tendsto (fun s => size Ω 4 (truncated χ s - truncated χ t)) (𝓝 t) (𝓝 0) := by
  have hlog : ContinuousAt (fun s : ℝ => Real.log (1 + s)) t := by
    have hsum : ContinuousAt (fun s : ℝ => 1 + s) t :=
      continuousAt_const.add continuousAt_id
    exact hsum.log (show (1 : ℝ) + t ≠ 0 by positivity)
  have hlim : Tendsto
      (fun s : ℝ => (2 * A) ^ 2 * (A * |Real.log (1 + t) - Real.log (1 + s)|))
      (𝓝 t) (𝓝 0) := by
    have hc : ContinuousAt
        (fun s : ℝ => (2 * A) ^ 2 * (A * |Real.log (1 + t) - Real.log (1 + s)|))
        t :=
      continuousAt_const.mul
        (continuousAt_const.mul (continuousAt_const.sub hlog).abs)
    simpa only [sub_self, abs_zero, mul_zero] using hc.tendsto
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hε4 : (0 : ℝ) < ε ^ 4 := by positivity
  filter_upwards [Ioi_mem_nhds ht, hlim.eventually (Iio_mem_nhds hε4)]
    with s hs hsmall
  change 0 < s at hs
  have hb := truncated_fourth_bound hs.le ht.le ha
  have hlt : size Ω 4 (truncated χ s - truncated χ t) ^ 4 < ε ^ 4 :=
    lt_of_le_of_lt hb hsmall
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (size_nonneg Ω 4 (truncated χ s - truncated χ t))]
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le h 4)) hlt

end ExteriorFlow
