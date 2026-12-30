-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.GaussianMass

/-! # Spatial Lp estimates for the Gaussian at arbitrary finite exponent -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ENNReal

private lemma gaussian_pos_aux {t : ℝ} (ht : 0 < t) (x : Plane) :
    0 < gaussian t x := by
  unfold gaussian
  positivity

private lemma gaussian_upper_aux {t : ℝ} (ht : 0 < t) (x : Plane) :
    gaussian t x ≤ 1 / t := by
  have hnum : Real.exp (-‖x‖^2 / (4*t)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hd : t ≤ 4 * Real.pi * t := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 4 * Real.pi by linarith [Real.pi_gt_three]) ht.le
  unfold gaussian
  calc
    _ ≤ 1 / (4 * Real.pi * t) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 1 / t := one_div_le_one_div_of_le ht hd

private lemma gaussian_rpow_le_aux {t p : ℝ} (ht : 0 < t) (hp : 1 ≤ p)
    (x : Plane) :
    ‖gaussian t x‖ ^ p ≤ (1 / t) ^ (p - 1) * gaussian t x := by
  have hx := gaussian_pos_aux ht x
  rw [Real.norm_eq_abs, abs_of_pos hx]
  calc
    gaussian t x ^ p = gaussian t x ^ (p - 1 + 1) := by
      rw [sub_add_cancel]
    _ = gaussian t x ^ (p - 1) * gaussian t x := by
      rw [Real.rpow_add hx, Real.rpow_one]
    _ ≤ (1 / t) ^ (p - 1) * gaussian t x :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx.le (gaussian_upper_aux ht x)
          (sub_nonneg.mpr hp)) hx.le

private lemma gaussian_integral_rpow_aux {t p : ℝ} (ht : 0 < t) (hp : 1 ≤ p) :
    Integrable (fun x => ‖gaussian t x‖ ^ p) volume ∧
      (∫ x, ‖gaussian t x‖ ^ p) ≤ (1 / t) ^ (p - 1) := by
  obtain ⟨hg, hmass⟩ := gaussian_mass t ht
  have hdom : Integrable (fun x => (1 / t) ^ (p - 1) * gaussian t x) volume :=
    hg.const_mul _
  have hint : Integrable (fun x => ‖gaussian t x‖ ^ p) volume := by
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (hg.aestronglyMeasurable.aemeasurable.norm.pow_const p).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact gaussian_rpow_le_aux ht hp x
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ x, (1 / t) ^ (p - 1) * gaussian t x :=
      integral_mono hint hdom (gaussian_rpow_le_aux ht hp)
    _ = (1 / t) ^ (p - 1) := by
      rw [integral_const_mul, hmass, mul_one]

private lemma gaussian_scale_rpow_aux {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ((1 / t) ^ (p - 1)) ^ p⁻¹ = t ^ (p⁻¹ - 1) := by
  have hi : 1 / t = t ^ (-1 : ℝ) := by
    rw [Real.rpow_neg ht.le, Real.rpow_one, one_div]
  rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / t), hi, ← Real.rpow_mul ht.le]
  congr 1
  rw [sub_mul, mul_inv_cancel₀ hp.ne', one_mul]
  ring

theorem gaussian_lp {q : ℝ≥0∞} (h1 : 1 ≤ q) (hq : q ≠ ⊤) :
    ∃ M : ℝ, 0 < M ∧ ∀ t > 0, MemLp (gaussian t) q volume ∧
      lpNorm (gaussian t) q volume ≤ M * t^((q⁻¹).toReal-1) := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one h1).ne'
  have hp : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq h1
  have hp0 : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hp
  refine ⟨1, zero_lt_one, ?_⟩
  intro t ht
  have hg := (gaussian_mass t ht).1
  obtain ⟨hint, hbound⟩ := gaussian_integral_rpow_aux ht hp
  have hmem : MemLp (gaussian t) q volume := by
    rw [← integrable_norm_rpow_iff]
    all_goals
      first
      | exact hint
      | exact hg.aestronglyMeasurable
      | exact hq0
      | exact hq
  refine ⟨hmem, ?_⟩
  have hnonneg : 0 ≤ ∫ x, ‖gaussian t x‖ ^ q.toReal := by
    apply integral_nonneg
    intro x
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hroot :
      (∫ x, ‖gaussian t x‖ ^ q.toReal) ^ (q.toReal)⁻¹ ≤
        t ^ ((q.toReal)⁻¹ - 1) := by
    calc
      _ ≤ ((1 / t) ^ (q.toReal - 1)) ^ (q.toReal)⁻¹ :=
        Real.rpow_le_rpow hnonneg hbound (inv_nonneg.mpr hp0.le)
      _ = t ^ ((q.toReal)⁻¹ - 1) := gaussian_scale_rpow_aux ht hp0
  rw [one_mul, lpNorm_eq_integral_norm_rpow_toReal]
  · simpa only [one_div, ENNReal.toReal_inv] using hroot
  all_goals
    first
    | exact hg.aestronglyMeasurable
    | exact hq0
    | exact hq

end ExteriorFlow
