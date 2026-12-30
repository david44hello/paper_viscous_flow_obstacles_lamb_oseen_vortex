-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Scaling

/-! # L² isometry of the parabolic dilation and transport of test functions -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

def stretch (r : ℝ) (z x : Plane) : Plane := r • (x+z)

def zoomField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (z : Plane) (f : Plane → E) (x : Plane) := r • f (stretch r z x)

def pullTest (r : ℝ) (z : Plane) (φ : Plane → ℝ) (x : Plane) := φ (r⁻¹ • x - z)

variable {r : ℝ} {z : Plane} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_stretch (hr : 0 < r) (z : Plane) (f : Plane → ℝ) :
    (∫ x, f (stretch r z x)) = (r^2)⁻¹ * (∫ x, f x) := by
  let g := fun x : Plane => f (r • x)
  change (∫ x, g (x+z)) = _
  rw [integral_add_right_eq_self]
  dsimp only [g]
  rw [Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le)]
  simp [Plane, smul_eq_mul]

theorem stretch_l2 {f : Plane → E} (hr : 0 < r) (z : Plane) (hf : MemLp f 2 volume) :
    MemLp (zoomField r z f) 2 volume ∧ size univ 2 (zoomField r z f) = size univ 2 f := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hm : AEStronglyMeasurable (zoomField r z f) volume := by
    have hm' := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hr.ne')
    exact (hm'.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume z).quasiMeasurePreserving).const_smul r
  have hnorm : (fun x => ‖zoomField r z f x‖^2) = fun x => r^2 * ‖f (stretch r z x)‖^2 := by
    funext x
    rw [zoomField,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
  have hg : MemLp (zoomField r z f) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm,hnorm]
    have hj := (integrable_comp_smul_iff volume (fun y => ‖f y‖^2) hr.ne').mpr hi
    exact (hj.comp_add_right z).const_mul _
  refine ⟨hg,?_⟩
  have hi₂ : (∫ x, ‖zoomField r z f x‖^2) = ∫ x, ‖f x‖^2 := by
    rw [hnorm,integral_const_mul,integral_stretch hr z (fun y => ‖f y‖^2),
      mul_inv_cancel_left₀ (by positivity : r^2 ≠ 0)]
  unfold size
  rw [Measure.restrict_univ,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num
  rw [hi₂]

theorem pull_test {φ : Plane → ℝ} (hφ : scalarTest univ φ) (hr : 0 < r) (z : Plane) :
    scalarTest univ (pullTest r z φ) := by
  refine ⟨?_,?_,subset_univ _⟩
  · have hb : ContDiff ℝ ∞ (fun x : Plane => r⁻¹ • x - z) := by fun_prop
    exact hφ.1.comp hb
  · have hk : HasCompactSupport (fun x => φ (x-z)) := by
      simp only [sub_eq_add_neg]
      exact hφ.2.1.comp_homeomorph (Homeomorph.addRight (-z))
    exact hk.comp_smul (inv_ne_zero hr.ne')

theorem pull_derivative {φ : Plane → ℝ} (hφ : scalarTest univ φ) (hr : 0 < r)
    (z x : Plane) (j : Fin 2) :
    partialAt j (pullTest r z φ) (stretch r z x) = r⁻¹ * partialAt j φ x := by
  let b : Plane → Plane := fun y => r⁻¹ • y - z
  have hb : HasFDerivAt b (r⁻¹ • ContinuousLinearMap.id ℝ Plane) (stretch r z x) :=
    ((hasFDerivAt_id _).const_smul r⁻¹).sub_const z
  have he : b (stretch r z x) = x := by
    simp [b,stretch,inv_smul_smul₀ hr.ne']
  have hφ' := hφ.1.differentiable (by simp) (b (stretch r z x))
  have hcomp := hφ'.hasFDerivAt.comp (stretch r z x) hb
  unfold partialAt
  change fderiv ℝ (φ ∘ b) (stretch r z x) (basis j) = _
  rw [hcomp.fderiv, he]
  simp

end ExteriorFlow
