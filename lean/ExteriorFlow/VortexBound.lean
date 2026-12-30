-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Pointwise estimate for the compact correction -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem norm_rotate (x : Plane) : ‖rotate x‖ = ‖x‖ := by
  have h : ‖rotate x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
    change (-x 1) * (-x 1) + x 0 * x 0 = x 0 * x 0 + x 1 * x 1
    ring
  rw [← Real.sqrt_sq (norm_nonneg (rotate x)), h, Real.sqrt_sq (norm_nonneg x)]

theorem oseen_norm_bound (t : ℝ) (ht : 0 < t) (x : Plane) :
    ‖oseen t x‖ ≤ ‖x‖ / (8 * Real.pi * t) := by
  have ha : 0 ≤ ‖x‖ ^ 2 / (4 * t) := by positivity
  have hnonneg : 0 ≤ 1 - Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr ha
  have hupper : 1 - Real.exp (-‖x‖ ^ 2 / (4 * t)) ≤ ‖x‖ ^ 2 / (4 * t) := by
    rw [neg_div]
    linarith only [Real.add_one_le_exp (-(‖x‖ ^ 2 / (4 * t)))]
  have hden : 0 ≤ 2 * Real.pi * ‖x‖ ^ 2 := by positivity
  rw [oseen, norm_smul, norm_rotate, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hnonneg hden)]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  calc
    _ ≤ (‖x‖ ^ 2 / (4 * t)) / (2 * Real.pi * ‖x‖ ^ 2) * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hupper hden) (norm_nonneg _)
    _ = ‖x‖ / (8 * Real.pi * t) := by
      field_simp
      ring

private theorem continuous_rotate : Continuous rotate := by
  have hi : Isometry rotate := by
    apply Isometry.of_dist_eq
    intro x y
    have hsub : rotate x - rotate y = rotate (x - y) := by
      ext i
      fin_cases i
      · change -x 1 - -y 1 = -(x 1 - y 1)
        ring
      · rfl
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_rotate]
  exact hi.continuous

private theorem measurable_theta (t : ℝ) : Measurable (theta t) := by
  have hc : Measurable (fun x : Plane =>
      (1 - Real.exp (-‖x‖ ^ 2 / (4 * (1 + t)))) / (2 * Real.pi * ‖x‖ ^ 2)) := by
    fun_prop
  exact hc.smul continuous_rotate.measurable

private theorem measurable_correction {Ω : Region} {χ : Plane → ℝ}
    (hχ : Cutoff Ω χ) (t : ℝ) :
    Measurable (truncated χ t - theta t) := by
  have hθ := measurable_theta t
  exact (hχ.smooth.continuous.measurable.smul hθ).sub hθ

private theorem correction_pointwise {Ω : Region} {χ : Plane → ℝ}
    (hχ : Cutoff Ω χ) {R : ℝ} (hR : 1 ≤ R)
    (hout : ∀ x, 2 * R ≤ ‖x‖ → χ x = 1)
    {t : ℝ} (ht : 1 ≤ t) (x : Plane) :
    ‖(truncated χ t - theta t) x‖ ≤
      ‖(t⁻¹ • ((Metric.closedBall (0 : Plane) (2 * R)).indicator
        (fun _ => 2 * R / (8 * Real.pi)))) x‖ := by
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) (2 * R)
  · have hx' : ‖x‖ ≤ 2 * R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hcoef : ‖χ x - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [(hχ.range x).1]
      · linarith [(hχ.range x).2]
    have heq : (truncated χ t - theta t) x = (χ x - 1) • theta t x := by
      simp only [Pi.sub_apply, truncated, sub_smul, one_smul]
    calc
      ‖(truncated χ t - theta t) x‖ = ‖χ x - 1‖ * ‖theta t x‖ := by
        rw [heq, norm_smul]
      _ ≤ ‖theta t x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hcoef
      _ ≤ ‖x‖ / (8 * Real.pi * (1 + t)) :=
        oseen_norm_bound (1 + t) (by positivity) x
      _ ≤ ‖x‖ / (8 * Real.pi * t) := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 * R / (8 * Real.pi * t) :=
        div_le_div_of_nonneg_right hx' (by positivity)
      _ = ‖(t⁻¹ • ((Metric.closedBall (0 : Plane) (2 * R)).indicator
          (fun _ => 2 * R / (8 * Real.pi)))) x‖ := by
        rw [Pi.smul_apply, Set.indicator_of_mem hx, smul_eq_mul,
          Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ t⁻¹ * (2 * R / (8 * Real.pi)))]
        field_simp
  · have hx' : ¬ ‖x‖ ≤ 2 * R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    rw [Pi.sub_apply, truncated, hout x (lt_of_not_ge hx').le, one_smul,
      sub_self, norm_zero]
    exact norm_nonneg _

private theorem size_eq_toReal_of_mem {Ω : Region} {p : ℝ} {f : Field}
    (_hf : MemLp f (ENNReal.ofReal p) (volume.restrict Ω)) :
    size Ω p f = (eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
  simp [size, lpNorm]

theorem cutoff_lp_bound {Ω : Region} {χ : Plane → ℝ} (hχ : Cutoff Ω χ)
    (p : ℝ) (_hp : 2 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 1,
      MemLp (truncated χ t - theta t) (ENNReal.ofReal p) (volume.restrict Ω) ∧
      size Ω p (truncated χ t - theta t) ≤ K / t := by
  obtain ⟨R, hR, _, _, hout⟩ := hχ.radii
  let μ : Measure Plane := volume.restrict Ω
  let q := ENNReal.ofReal p
  let s : Set Plane := Metric.closedBall 0 (2 * R)
  let g : Plane → ℝ := s.indicator (fun _ => 2 * R / (8 * Real.pi))
  have hs : MeasurableSet s := measurableSet_closedBall
  have hsfin : μ s < ⊤ := by
    dsimp only [μ]
    rw [Measure.restrict_apply hs]
    exact lt_of_le_of_lt (measure_mono inter_subset_left)
      (isCompact_closedBall (0 : Plane) (2 * R)).measure_lt_top
  have hg : MemLp g q μ := by
    unfold g
    apply memLp_indicator_const
    · exact hs.nullMeasurableSet
    · exact Or.inr hsfin.ne
  refine ⟨(eLpNorm g q μ).toReal + 1, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have hdom : ∀ x, ‖(truncated χ t - theta t) x‖ ≤ ‖(t⁻¹ • g) x‖ :=
    correction_pointwise hχ hR hout ht
  have hmajor : MemLp (t⁻¹ • g) q μ := hg.const_smul _
  have hf : MemLp (truncated χ t - theta t) q μ :=
    hmajor.mono (measurable_correction hχ t).aestronglyMeasurable
      (Filter.Eventually.of_forall hdom)
  refine ⟨hf, ?_⟩
  have hle : eLpNorm (truncated χ t - theta t) q μ ≤ eLpNorm (t⁻¹ • g) q μ := by
    exact eLpNorm_mono hf.aestronglyMeasurable hdom
  calc
    size Ω p (truncated χ t - theta t) =
        (eLpNorm (truncated χ t - theta t) q μ).toReal :=
      size_eq_toReal_of_mem hf
    _ ≤ (eLpNorm (t⁻¹ • g) q μ).toReal :=
      ENNReal.toReal_mono hmajor.eLpNorm_lt_top.ne hle
    _ = ‖t⁻¹‖ * (eLpNorm g q μ).toReal := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp
    _ = (eLpNorm g q μ).toReal / t := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), div_eq_mul_inv, mul_comm]
    _ ≤ ((eLpNorm g q μ).toReal + 1) / t :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht0.le

end ExteriorFlow
