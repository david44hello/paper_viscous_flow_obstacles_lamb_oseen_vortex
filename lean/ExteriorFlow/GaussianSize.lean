-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.GaussianMass

/-! # Second norm of the heat kernel -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem gaussian_sq_le (t : ℝ) (ht : 0 < t) (x : Plane) :
    ‖gaussian t x‖ ^ 2 ≤ (1 / (4 * Real.pi * t)) * gaussian t x := by
  have hn : 0 ≤ gaussian t x := by
    unfold gaussian
    positivity
  have hu : gaussian t x ≤ 1 / (4 * Real.pi * t) := by
    unfold gaussian
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hn, pow_two]
  exact mul_le_mul_of_nonneg_right hu hn

private theorem gaussian_sq_integral (t : ℝ) (ht : 0 < t) :
    Integrable (fun x => ‖gaussian t x‖ ^ 2) volume ∧
      (∫ x, ‖gaussian t x‖ ^ 2) ≤ 1 / (4 * Real.pi * t) := by
  obtain ⟨hi, hm⟩ := gaussian_mass t ht
  have hmajor :
      Integrable (fun x => (1 / (4 * Real.pi * t)) * gaussian t x) volume :=
    hi.const_mul _
  have hsq : Integrable (fun x => ‖gaussian t x‖ ^ 2) volume := by
    refine hmajor.mono' ?_ ?_
    · have hc : Continuous (fun x => ‖gaussian t x‖ ^ 2) := by
        unfold gaussian
        fun_prop
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      change ‖‖gaussian t x‖ ^ 2‖ ≤ (1 / (4 * Real.pi * t)) * gaussian t x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact gaussian_sq_le t ht x
  refine ⟨hsq, ?_⟩
  calc
    (∫ x, ‖gaussian t x‖ ^ 2) ≤
        ∫ x, (1 / (4 * Real.pi * t)) * gaussian t x :=
      integral_mono hsq hmajor (gaussian_sq_le t ht)
    _ = 1 / (4 * Real.pi * t) := by
      rw [integral_const_mul, hm, mul_one]

open scoped ENNReal NNReal in
private theorem gaussian_lpNorm_two (f : Plane → ℝ)
    (hf : MemLp f 2 volume)
    (hsq : Integrable (fun x => ‖f x‖ ^ 2) volume) :
    lpNorm f 2 volume = (∫ x, ‖f x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hcoe (r : ℝ≥0) : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := by
    simp
  have henorm (x : Plane) : ENNReal.ofReal ‖f x‖ = ‖f x‖ₑ := by
    exact hcoe ‖f x‖₊
  have hpow (x : Plane) :
      ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f x‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), henorm]
    simpa only [Nat.cast_ofNat] using (ENNReal.rpow_natCast ‖f x‖ₑ 2)
  have hnorm : lpNorm f 2 volume = (eLpNorm f 2 volume).toReal := by
    simp [lpNorm]
  have he : eLpNorm f 2 volume =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    simp [eLpNorm, eLpNorm', hf.aestronglyMeasurable]
  have hint : (∫ x, ‖f x‖ ^ 2) =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg ‖f x‖)
      hsq.aestronglyMeasurable
  rw [hnorm, he, ← ENNReal.toReal_rpow, hint]
  simp only [hpow]

private theorem gaussian_scale_bound (t : ℝ) (ht : 0 < t) :
    (1 / (4 * Real.pi * t)) ^ ((1 : ℝ) / 2) =
      (1 / (4 * Real.pi)) ^ ((1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) := by
  have hdiv : 1 / (4 * Real.pi * t) = (1 / (4 * Real.pi)) / t := by
    field_simp
  rw [hdiv, Real.div_rpow (by positivity) ht.le,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
    Real.rpow_neg ht.le, ← div_eq_mul_inv]

theorem gaussian_size :
    ∃ K : ℝ, 0 < K ∧ ∀ t > 0, MemLp (gaussian t) 2 volume ∧
      size univ 2 (gaussian t) ≤ K * t ^ (-(1:ℝ)/2) := by
  refine ⟨(1 / (4 * Real.pi)) ^ ((1 : ℝ) / 2), by positivity, ?_⟩
  intro t ht
  obtain ⟨hsq, hbound⟩ := gaussian_sq_integral t ht
  have hmem : MemLp (gaussian t) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (gaussian_mass t ht).1.aestronglyMeasurable).2 hsq
  refine ⟨hmem, ?_⟩
  rw [size, Measure.restrict_univ, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
    gaussian_lpNorm_two (gaussian t) hmem hsq]
  calc
    (∫ x, ‖gaussian t x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        (1 / (4 * Real.pi * t)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) hbound (by norm_num)
    _ = (1 / (4 * Real.pi)) ^ ((1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) :=
      gaussian_scale_bound t ht

end ExteriorFlow
