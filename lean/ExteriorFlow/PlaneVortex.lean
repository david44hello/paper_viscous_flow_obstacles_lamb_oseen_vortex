-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.BiotBounds
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.VortexBound

/-! # Higher norms of the Oseen vortex by dilation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem oseen_power_integrable {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    Integrable (fun x => ‖oseen t x‖ ^ p) volume := by
  let C := 2 + 2 / (8 * Real.pi * t)
  have hC : 0 < C := by dsimp [C]; positivity
  have hp' : 0 < p := by linarith
  have h (x : Plane) : ‖oseen t x‖ ≤ C / (1+‖x‖) := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total ‖x‖ 1 with hx|hx
    · have hh := (oseen_norm_bound t ht x).trans
        (div_le_div_of_nonneg_right hx (by positivity))
      calc
        _ ≤ (1 / (8 * Real.pi * t)) * 2 :=
          mul_le_mul hh (by linarith) (by positivity) (by positivity)
        _ ≤ C := by dsimp [C]; simp only [div_eq_mul_inv]; linarith
    · have hx' : 0 < ‖x‖ := by linarith
      have hle := vortex_tail ht x
      calc
        _ ≤ ‖x‖⁻¹ * (2 * ‖x‖) :=
          mul_le_mul hle (by linarith) (by positivity) (by positivity)
        _ = 2 := by field_simp
        _ ≤ C := le_add_of_nonneg_right (by positivity)
  have hi : Integrable (fun x : Plane => (1+‖x‖)^(-p)) volume :=
    integrable_one_add_norm (by simpa [Plane] using hp)
  refine (hi.const_mul (C^p)).mono' ((smooth_oseen t ht).continuous.norm.rpow_const
    (fun _ => Or.inr hp'.le)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (Real.rpow_le_rpow (norm_nonneg _) (h x) hp'.le).trans_eq ?_
  rw [Real.div_rpow hC.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]

private theorem oseen_memLp_power {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    MemLp (oseen t) (ENNReal.ofReal p) volume := by
  have hp' : 0 < p := by linarith
  rw [← integrable_norm_rpow_iff (smooth_oseen t ht).continuous.aestronglyMeasurable
    (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp'.le]
  exact oseen_power_integrable hp ht

private theorem oseen_size_integral {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    size univ p (oseen t) = (∫ x, ‖oseen t x‖ ^ p) ^ (1 / p) := by
  rw [size, Measure.restrict_univ, lpNorm_eq_integral_norm_rpow_toReal
    (by positivity) ENNReal.ofReal_ne_top (smooth_oseen t ht).continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div]

private theorem oseen_dilate {a : ℝ} (ha : 0 < a) (x : Plane) :
    oseen (a ^ 2) (a • x) = a⁻¹ • oseen 1 x := by
  by_cases hx : x = 0
  · subst x
    simp [oseen]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hr : rotate (a • x) = a • rotate x := by
    ext i
    fin_cases i <;> simp [rotate]
  have he : -(a * ‖x‖) ^ 2 / (4 * a ^ 2) =
      -‖x‖ ^ 2 / (4 * (1 : ℝ)) := by
    field_simp [ha.ne']
  unfold oseen
  rw [hr, norm_smul, Real.norm_eq_abs, abs_of_pos ha, he,
    smul_smul, smul_smul]
  congr 1
  field_simp [ha.ne', hx', Real.pi_ne_zero]

private theorem plane_integral_dilate {a : ℝ} (ha : 0 < a) (f : Plane → ℝ) :
    (∫ x : Plane, f (a⁻¹ • x)) = a ^ 2 * ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg volume f a⁻¹ (hR := by positivity)]
  simp [Plane, smul_eq_mul]

private theorem oseen_integral_dilate {a : ℝ} (ha : 0 < a) (p : ℝ) :
    (∫ x, ‖oseen (a ^ 2) x‖ ^ p) =
      (a⁻¹) ^ p * (a ^ 2 * ∫ x, ‖oseen 1 x‖ ^ p) := by
  calc
    (∫ x, ‖oseen (a ^ 2) x‖ ^ p) =
        ∫ x : Plane, (a⁻¹) ^ p * ‖oseen 1 (a⁻¹ • x)‖ ^ p := by
      apply integral_congr_ae
      filter_upwards with x
      have hx := oseen_dilate ha (a⁻¹ • x)
      rw [smul_inv_smul₀ ha.ne'] at hx
      rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
        Real.mul_rpow (inv_pos.mpr ha).le (norm_nonneg _)]
    _ = (a⁻¹) ^ p * (a ^ 2 * ∫ x, ‖oseen 1 x‖ ^ p) := by
      rw [integral_const_mul]
      exact congrArg (fun b : ℝ => (a⁻¹) ^ p * b)
        (plane_integral_dilate ha (fun x => ‖oseen 1 x‖ ^ p))

private theorem oseen_scale_algebra {a p I : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hI : 0 ≤ I) :
    ((a⁻¹) ^ p * (a ^ 2 * I)) ^ (1 / p) =
      I ^ (1 / p) * (a ^ 2) ^ (1 / p - 1 / 2 : ℝ) := by
  have hcancel : p * (1 / p) = 1 := by
    field_simp [hp.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg (inv_pos.mpr ha).le p)
      (mul_nonneg (sq_nonneg a) hI),
    Real.mul_rpow (sq_nonneg a) hI,
    ← Real.rpow_mul (inv_pos.mpr ha).le, hcancel, Real.rpow_one,
    Real.rpow_sub (pow_pos ha 2), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
  ring

private theorem oseen_size_dilate {a p : ℝ} (ha : 0 < a) (hp : 2 < p) :
    size univ p (oseen (a ^ 2)) =
      size univ p (oseen 1) * (a ^ 2) ^ (1 / p - 1 / 2 : ℝ) := by
  have hp' : 0 < p := by linarith
  have ha' : 0 < a ^ 2 := pow_pos ha 2
  have h₁ : 0 < (1 : ℝ) := one_pos
  have hI : 0 ≤ ∫ x, ‖oseen 1 x‖ ^ p :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  rw [oseen_size_integral hp' ha',
    oseen_size_integral hp' h₁,
    oseen_integral_dilate ha p]
  exact oseen_scale_algebra ha hp' hI

theorem oseen_finite_power {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, MemLp (oseen t) (ENNReal.ofReal p) volume ∧
      size univ p (oseen t) ≤ C * t ^ (1/p - 1/2) := by
  refine ⟨size univ p (oseen 1) + 1, ?_, ?_⟩
  · linarith [size_nonneg univ p (oseen 1)]
  intro t ht
  refine ⟨oseen_memLp_power hp ht, ?_⟩
  have he := oseen_size_dilate (Real.sqrt_pos.mpr ht) hp
  rw [Real.sq_sqrt ht.le] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)

end ExteriorFlow
