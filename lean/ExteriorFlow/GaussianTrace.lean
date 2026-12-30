-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane

/-! # The heat kernel approaches a unit mass at the origin -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem gaussian_dilate {t : ℝ} (ht : 0 < t) (y : Plane) :
    gaussian t (Real.sqrt t • y) = t⁻¹ * gaussian 1 y := by
  have he : -(t * ‖y‖ ^ 2) / (4 * t) =
      -‖y‖ ^ 2 / (4 * (1 : ℝ)) := by
    field_simp
  unfold gaussian
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t),
    mul_pow, Real.sq_sqrt ht.le, he]
  have hpi := Real.pi_pos
  field_simp

private theorem integral_dilate_plane (f : Plane → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y : Plane, f (Real.sqrt t • y)) = t⁻¹ * (∫ x, f x) := by
  have hdim : Module.finrank ℝ Plane = 2 := by
    simp [Plane]
  rw [Measure.integral_comp_smul]
  simp [hdim, smul_eq_mul, abs_of_pos ht,
    Real.sq_sqrt ht.le]

private theorem gaussian_change_variables (φ : Plane → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x, gaussian t x * φ x) =
      ∫ y, gaussian 1 y * φ (Real.sqrt t • y) := by
  apply mul_left_cancel₀ (inv_ne_zero ht.ne')
  rw [← integral_dilate_plane (fun x => gaussian t x * φ x) ht,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [gaussian_dilate ht, mul_assoc]

private theorem scalarTest_norm_bound {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    ∃ C : ℝ, ∀ x : Plane, ‖φ x‖ ≤ C := by
  have hc : Continuous φ := hφ.1.continuous
  have hk : IsCompact (tsupport φ) := hφ.2.1
  obtain ⟨C, hC⟩ := (hk.image hc.norm).bddAbove
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : φ x = 0
  · simp [hx]
  · have hx' : x ∈ tsupport φ :=
      subset_closure (show x ∈ Function.support φ from hx)
    have hle : ‖φ x‖ ≤ C := hC ⟨x, hx', rfl⟩
    exact hle.trans (le_max_left _ _)

theorem gaussian_trace
    (hm : Integrable (gaussian 1) volume) (hn : (∫ x, gaussian 1 x) = 1)
    {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    Tendsto (fun t => ∫ x, gaussian t x * φ x) (𝓝[>] 0) (𝓝 (φ 0)) := by
  have hc : Continuous φ := hφ.1.continuous
  obtain ⟨C, hC⟩ := scalarTest_norm_bound hφ
  have hlim :
      Tendsto (fun t : ℝ => ∫ y : Plane, gaussian 1 y * φ (Real.sqrt t • y))
        (𝓝[>] 0) (𝓝 (∫ y : Plane, gaussian 1 y * φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : Plane => ‖gaussian 1 y‖ * C) ?_ ?_ (hm.norm.mul_const C) ?_
    · refine Eventually.of_forall fun t => ?_
      have hs : Continuous (fun y : Plane => Real.sqrt t • y) := by
        have hconst : Continuous (fun _ : Plane => Real.sqrt t) := continuous_const
        have hid : Continuous (fun y : Plane => y) := continuous_id
        exact hconst.smul hid
      exact hm.aestronglyMeasurable.mul (hc.comp hs).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · refine Eventually.of_forall fun y => ?_
      have hs : Continuous (fun t : ℝ => Real.sqrt t • y) := by
        have hy : Continuous (fun _ : ℝ => y) := continuous_const
        exact Real.continuous_sqrt.smul hy
      have ht : Tendsto (fun t : ℝ => Real.sqrt t • y) (𝓝[>] 0) (𝓝 (0 : Plane)) := by
        have h := (hs.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [Real.sqrt_zero, zero_smul] using h
      exact tendsto_const_nhds.mul ((hc.tendsto 0).comp ht)
  rw [integral_mul_const, hn, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (gaussian_change_variables φ ht).symm

end ExteriorFlow
