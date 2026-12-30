-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.ChangeVariables

/-! # Solenoidality and weak gradients after dilation and translation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {r : ℝ} {Ω : Region} {v : Field}

theorem zoom_solenoidal (hr : 0 < r) (z : Plane) (hv : solenoidal univ v) :
    solenoidal univ (zoomField r z v) := by
  intro φ hφ
  let g := fun x => ∑ i, v x i * partialAt i (pullTest r z φ) x
  have hzero : (∫ x, g x) = 0 := by
    simpa only [Measure.restrict_univ] using hv _ (pull_test hφ hr z)
  have he (x : Plane) : (∑ i, zoomField r z v x i * partialAt i φ x) =
      r^2 * g (stretch r z x) := by
    unfold g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull_derivative hφ hr z x i]
    change r * v (stretch r z x) i * partialAt i φ x = _
    field_simp
  rw [Measure.restrict_univ]
  simp_rw [he]
  rw [integral_const_mul,integral_stretch hr z g,hzero,mul_zero,mul_zero]

theorem zoom_jac (hr : 0 < r) (z : Plane) {G : Plane → Matrix2}
    (hg : weakJac univ v G) :
    weakJac univ (zoomField r z v) (r • zoomField r z G) := by
  have hi := hg.1
  rw [Measure.restrict_univ] at hi
  refine ⟨by rw [Measure.restrict_univ]; exact (stretch_l2 hr z hi).1.const_smul r,?_⟩
  intro φ hφ i j
  let ψ := pullTest r z φ
  let f := fun x => v x i * partialAt j ψ x
  let g := fun x => G x (i,j) * ψ x
  have h : (∫ x, f x) = -(∫ x, g x) := by
    simpa only [Measure.restrict_univ] using hg.2 _ (pull_test hφ hr z) i j
  have hf (x : Plane) : zoomField r z v x i * partialAt j φ x = r^2 * f (stretch r z x) := by
    unfold f ψ
    rw [pull_derivative hφ hr z]
    change r * v (stretch r z x) i * partialAt j φ x = _
    field_simp
  have hg' (x : Plane) :
      (r • zoomField r z G) x (i,j) * φ x = r^2 * g (stretch r z x) := by
    change r * (r * G (stretch r z x) (i,j)) * φ x = _
    have hid : ψ (stretch r z x) = φ x := by
      simp [ψ,pullTest,stretch,inv_smul_smul₀ hr.ne']
    unfold g
    rw [hid]
    ring
  rw [Measure.restrict_univ]
  simp_rw [hf,hg']
  rw [integral_const_mul,integral_const_mul,integral_stretch hr z f,integral_stretch hr z g,h]
  ring

theorem zero_extension (ho : MeasurableSet Ω) (hv : energySpace Ω v) :
    energySpace univ (Ω.indicator v) := by
  refine ⟨by rw [Measure.restrict_univ]; exact
    (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hv.1,?_⟩
  intro φ hφ
  have he : (fun x => ∑ i, Ω.indicator v x i * partialAt i φ x) =
      Ω.indicator (fun x => ∑ i, v x i * partialAt i φ x) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [Measure.restrict_univ,he,integral_indicator ho]
  exact hv.2 φ hφ

theorem extension_norm {E : Type} [NormedAddCommGroup E] (ho : MeasurableSet Ω)
    {f : Plane → E} (hf : MemLp f 2 (volume.restrict Ω)) :
    size univ 2 (Ω.indicator f) = size Ω 2 f := by
  have hi := integral_extended_power ho (p := 2) (f := f) (by decide) (by norm_num; exact hf)
  have he := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hf
  have hh := integral_extended_power (Ω := univ) MeasurableSet.univ (p := 2)
    (f := Ω.indicator f) (by decide) (by norm_num; exact he)
  norm_num at hi hh
  exact (sq_eq_sq₀ (size_nonneg _ _ _) (size_nonneg _ _ _)).mp (hh.2.symm.trans hi.2)

end ExteriorFlow
