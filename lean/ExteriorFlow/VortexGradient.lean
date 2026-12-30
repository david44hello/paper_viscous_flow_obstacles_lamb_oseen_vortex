-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.VortexBound

/-! # Gradient decay for the spatial cutoff of the vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

private theorem differentiableAt_theta {t : ℝ} (ht : 1 ≤ t)
    {x : Plane} (_hx : x ≠ 0) : DifferentiableAt ℝ (theta t) x :=
  (smooth_oseen (1+t) (by linarith)).differentiable (by simp) x

private theorem plane_abs_apply_le (v : Plane) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs, EuclideanSpace.norm_eq v]
  calc
    ‖v i‖ = Real.sqrt (‖v i‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ k, ‖v k‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem matrix_norm_le_twice {v : Matrix2} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i j : Fin 2, |v (i,j)| ≤ b) :
    ‖v‖ ≤ 2 * b := by
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ ij, ‖v ij‖ ^ 2) ≤
        Real.sqrt (∑ _ij : Fin 2 × Fin 2, b ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro ij _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact h ij.1 ij.2
    _ = 2 * b := by
      have he : (∑ _ij : Fin 2 × Fin 2, b ^ 2) = (2 * b) ^ 2 := by
        simp [Fintype.card_prod, nsmul_eq_mul]; ring
      rw [he, Real.sqrt_sq (by positivity)]

private theorem jac_correction_entry {Ω : Region} {χ : Plane → ℝ}
    (hχ : Cutoff Ω χ) {t : ℝ} (ht : 1 ≤ t)
    {x : Plane} (hx : x ≠ 0) (i j : Fin 2) :
    jac (truncated χ t - theta t) x (i,j) =
      (χ x - 1) * jac (theta t) x (i,j) +
        fderiv ℝ χ x (basis j) * theta t x i := by
  have hc : DifferentiableAt ℝ χ x :=
    hχ.smooth.differentiable (by simp) x
  have hu := differentiableAt_theta ht hx
  have hp := (hc.hasFDerivAt.sub_const (1 : ℝ)).smul hu.hasFDerivAt
  have he : truncated χ t - theta t =
      (fun y => χ y - 1) • theta t := by
    funext y
    simp [truncated, sub_smul]
  rw [he]
  change fderiv ℝ ((fun y => χ y - 1) • theta t) x (basis j) i =
    (χ x - 1) * fderiv ℝ (theta t) x (basis j) i +
      fderiv ℝ χ x (basis j) * theta t x i
  rw [hp.fderiv]
  simp

private theorem jac_correction_entry_bound {Ω : Region} {χ : Plane → ℝ}
    (hχ : Cutoff Ω χ) {R A t : ℝ} (hR : 1 ≤ R) (ht : 1 ≤ t)
    {x : Plane} (hx : x ≠ 0) (hxR : ‖x‖ ≤ 2 * R)
    (hA : ‖fderiv ℝ χ x‖ ≤ A) (i j : Fin 2)
    (hd : |jac (theta t) x (i,j)| ≤ 5 / (8 * Real.pi * (1 + t))) :
    |jac (truncated χ t - theta t) x (i,j)| ≤
      ((5 + A * (2 * R)) / (8 * Real.pi)) / t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1 + t := by linarith
  have hR0 : 0 < R := by linarith
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hc : |χ x - 1| ≤ 1 := by
    obtain ⟨hl, hu⟩ := hχ.range x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hD : |fderiv ℝ χ x (basis j)| ≤ A := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ χ x).le_opNorm (basis j)).trans ?_
    simpa [basis] using hA
  have hv : |theta t x i| ≤ 2 * R / (8 * Real.pi * (1 + t)) := by
    calc
      |theta t x i| ≤ ‖theta t x‖ := plane_abs_apply_le _ _
      _ ≤ ‖x‖ / (8 * Real.pi * (1 + t)) :=
        oseen_norm_bound (1 + t) ht1 x
      _ ≤ 2 * R / (8 * Real.pi * (1 + t)) :=
        div_le_div_of_nonneg_right hxR (by positivity)
  rw [jac_correction_entry hχ ht hx i j]
  calc
    |(χ x - 1) * jac (theta t) x (i,j) +
        fderiv ℝ χ x (basis j) * theta t x i| ≤
        |(χ x - 1) * jac (theta t) x (i,j)| +
          |fderiv ℝ χ x (basis j) * theta t x i| :=
      abs_add_le _ _
    _ ≤ 1 * (5 / (8 * Real.pi * (1 + t))) +
          A * (2 * R / (8 * Real.pi * (1 + t))) := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul hc hd (abs_nonneg _) zero_le_one)
        (mul_le_mul hD hv (abs_nonneg _) hA0)
    _ = (5 + A * (2 * R)) / (8 * Real.pi * (1 + t)) := by
      ring
    _ ≤ (5 + A * (2 * R)) / (8 * Real.pi * t) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((5 + A * (2 * R)) / (8 * Real.pi)) / t := by
      rw [div_div]

private theorem jac_correction_outside {χ : Plane → ℝ} {R t : ℝ}
    (hout : ∀ y, 2 * R ≤ ‖y‖ → χ y = 1)
    {x : Plane} (hx : x ∉ Metric.closedBall (0 : Plane) (2 * R)) :
    jac (truncated χ t - theta t) x = 0 := by
  have hx' : 2 * R < ‖x‖ := by
    simpa [Metric.mem_closedBall] using hx
  have hU : IsOpen {y : Plane | 2 * R < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hn : {y : Plane | 2 * R < ‖y‖} ∈ 𝓝 x :=
    hU.mem_nhds hx'
  have he : (truncated χ t - theta t) =ᶠ[𝓝 x]
      (fun _ : Plane => (0 : Plane)) := by
    filter_upwards [hn] with y hy
    change 2 * R < ‖y‖ at hy
    simp [truncated, hout y hy.le]
  have hz : fderiv ℝ (truncated χ t - theta t) x = 0 := by
    rw [he.fderiv_eq]
    simp
  ext ij
  simp [jac, hz]

private theorem size_two_le_scaled {Ω : Region}
    {F : Plane → Matrix2} {g : Plane → ℝ} {t : ℝ}
    (hF : MemLp F 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (ht : 0 < t)
    (hdom : ∀ᵐ x ∂volume.restrict Ω, ‖F x‖ ≤ ‖(t⁻¹ • g) x‖) :
    size Ω 2 F ≤ (eLpNorm g 2 (volume.restrict Ω)).toReal / t := by
  have he : size Ω 2 F =
      (eLpNorm F 2 (volume.restrict Ω)).toReal := by
    unfold size
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    rfl
  have htg : MemLp (t⁻¹ • g) 2 (volume.restrict Ω) :=
    hg.const_smul _
  have hmono : eLpNorm F 2 (volume.restrict Ω) ≤
      eLpNorm (t⁻¹ • g) 2 (volume.restrict Ω) := by
    exact eLpNorm_mono_ae hF.aestronglyMeasurable hdom
  rw [he]
  calc
    (eLpNorm F 2 (volume.restrict Ω)).toReal ≤
        (eLpNorm (t⁻¹ • g) 2 (volume.restrict Ω)).toReal :=
      ENNReal.toReal_mono htg.eLpNorm_lt_top.ne hmono
    _ = (eLpNorm g 2 (volume.restrict Ω)).toReal / t := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [Real.norm_eq_abs, abs_of_pos ht, div_eq_mul_inv, mul_comm]

theorem cutoff_gradient_bound {Ω : Region} {χ : Plane → ℝ} (_ho : IsOpen Ω)
    (hχ : Cutoff Ω χ)
    (hd : ∀ t > 0, ∀ x : Plane, x ≠ 0 → ∀ i j : Fin 2,
      |jac (oseen t) x (i,j)| ≤ 5 / (8 * Real.pi * t))
    (hw : ∀ t ≥ 1, weakJac Ω (truncated χ t - theta t) (jac (truncated χ t - theta t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 1, ∃ G, weakJac Ω (truncated χ t - theta t) G ∧ size Ω 2 G ≤ C/t := by
  obtain ⟨R, hR, _, _, hout⟩ := hχ.radii
  let s := Metric.closedBall (0 : Plane) (2 * R)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hc : Continuous (fderiv ℝ χ) :=
    hχ.smooth.continuous_fderiv (by simp)
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  let B := (5 + A * (2 * R)) / (8 * Real.pi)
  let g : Plane → ℝ := s.indicator (fun _ => 2 * B)
  have hm : MeasurableSet s := hs.measurableSet
  have hμ : volume.restrict Ω ≤ (volume : Measure Plane) :=
    Measure.restrict_le_self
  have hfin : volume.restrict Ω s < ⊤ :=
    lt_of_le_of_lt (hμ s) hs.measure_lt_top
  have hg : MemLp g 2 (volume.restrict Ω) := by
    unfold g
    apply memLp_indicator_const
    · exact hm.nullMeasurableSet
    · exact Or.inr hfin.ne
  refine ⟨(eLpNorm g 2 (volume.restrict Ω)).toReal + 1,
    by positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1 + t := by linarith
  have hwt := hw t ht
  refine ⟨jac (truncated χ t - theta t), hwt, ?_⟩
  have hx0 : ∀ᵐ x ∂volume.restrict Ω, x ≠ (0 : Plane) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have hdom : ∀ᵐ x ∂volume.restrict Ω,
      ‖jac (truncated χ t - theta t) x‖ ≤ ‖(t⁻¹ • g) x‖ := by
    filter_upwards [hx0] with x hx
    by_cases hxs : x ∈ s
    · have hxR : ‖x‖ ≤ 2 * R := by
        simpa [s, Metric.mem_closedBall] using hxs
      have hAx : ‖fderiv ℝ χ x‖ ≤ A := hA x hxs
      have hA0 : 0 ≤ A := (norm_nonneg _).trans hAx
      have hR0 : 0 < R := by linarith
      have hB : 0 ≤ B := by
        unfold B
        positivity
      have hentry : ∀ i j : Fin 2,
          |jac (truncated χ t - theta t) x (i,j)| ≤ B / t := by
        intro i j
        exact jac_correction_entry_bound hχ hR ht hx hxR hAx i j
          (hd (1 + t) ht1 x hx i j)
      have hgx : g x = 2 * B := Set.indicator_of_mem hxs _
      rw [Pi.smul_apply, hgx, smul_eq_mul, Real.norm_eq_abs]
      calc
        ‖jac (truncated χ t - theta t) x‖ ≤ 2 * (B / t) :=
          matrix_norm_le_twice (by positivity) hentry
        _ = t⁻¹ * (2 * B) := by ring
        _ ≤ |t⁻¹ * (2 * B)| := le_abs_self _
    · rw [jac_correction_outside hout hxs, norm_zero]
      exact norm_nonneg _
  exact (size_two_le_scaled hwt.1 hg ht0 hdom).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht0.le)

end ExteriorFlow
