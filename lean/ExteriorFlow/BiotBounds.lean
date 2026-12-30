-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.BallBounds

/-! # Integral bounds for velocities with non-integrable tails -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open Metric

private lemma rotate_isometry (x : Plane) : ‖rotate x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  simp [rotate,add_comm]

theorem kernel_decay (x : Plane) : ‖biotKernel x‖ ≤ ‖x‖⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, biotKernel]
  have hp := norm_pos_iff.mpr hx
  rw [biotKernel,norm_smul,rotate_isometry,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp
  nlinarith [Real.pi_gt_three]

theorem vortex_tail {t : ℝ} (ht : 0 < t) (x : Plane) : ‖oseen t x‖ ≤ ‖x‖⁻¹ := by
  have h : oseen t x = (1 - Real.exp (-‖x‖^2/(4*t))) • biotKernel x := by
    rw [oseen,biotKernel,smul_smul]
    congr 1
    ring
  rw [h,norm_smul,Real.norm_eq_abs]
  have hle := Real.exp_le_one_iff.mpr (show -‖x‖^2/(4*t) ≤ 0 by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (Real.exp_pos _).le)).trans
    (kernel_decay x)

theorem measurable_biotKernel : Measurable biotKernel := by
  have hr : Continuous rotate := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi (f := fun x : Plane => ![-x 1, x 0]) ?_)
    intro i
    fin_cases i
    · change Continuous (fun x : Plane => -x 1)
      fun_prop
    · change Continuous (fun x : Plane => x 0)
      fun_prop
  unfold biotKernel
  exact (measurable_const.div (measurable_const.mul (measurable_norm.pow_const 2))).smul
    hr.measurable

private theorem kernel_slice (ω : Plane → ℝ) (x y : Plane) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z => ω y • biotKernel (z-y)) (ball x R) volume ∧
    (∫ z in ball x R, ‖ω y • biotKernel (z-y)‖) ≤ |ω y| * (3*Real.pi*R) := by
  obtain ⟨hi,hb⟩ := inverse_radius_integral x y hR
  have hm : Measurable (fun z => ω y • biotKernel (z-y)) :=
    (measurable_biotKernel.comp (show Measurable (fun z : Plane => z-y) by fun_prop)).const_smul (ω y)
  have hle (z : Plane) : ‖ω y • biotKernel (z-y)‖ ≤ |ω y| * ‖z-y‖⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (kernel_decay _) (abs_nonneg _)
  have hint := (hi.const_mul |ω y|).mono' hm.aestronglyMeasurable
    (Eventually.of_forall hle)
  refine ⟨hint,(integral_mono hint.norm (hi.const_mul |ω y|) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private theorem biot_on_product {ω : Plane → ℝ} (hw : Integrable ω volume)
    (x : Plane) {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : Plane × Plane => ω p.2 • biotKernel (p.1-p.2))
      ((volume.restrict (ball x R)).prod volume) := by
  let μ := volume.restrict (ball x R)
  let F := fun p : Plane × Plane => ω p.2 • biotKernel (p.1-p.2)
  have hm : AEStronglyMeasurable F (μ.prod volume) :=
    hw.aestronglyMeasurable.comp_snd.smul
      (measurable_biotKernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hs : ∀ y, (∫ z, ‖F (z,y)‖ ∂μ) ≤ |ω y| * (3*Real.pi*R) :=
    fun y => (kernel_slice ω x y hR).2
  have hg := hw.abs.mul_const (3*Real.pi*R)
  have hi : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff' hm).2 ⟨Eventually.of_forall
      (fun y => (kernel_slice ω x y hR).1), ?_⟩
    refine hg.mono' hm.prod_swap.norm.integral_prod_right' ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hs y
  exact hi

theorem biot_kernel_integrable {ω : Plane → ℝ} (hw : Integrable ω volume) :
    ∀ᵐ x ∂volume, Integrable (fun y => ω y • biotKernel (x-y)) volume := by
  have h (n : ℕ) : ∀ᵐ x ∂volume, x ∈ ball (0 : Plane) (n+1 : ℝ) →
      Integrable (fun y => ω y • biotKernel (x-y)) volume := by
    rw [← ae_restrict_iff' measurableSet_ball]
    have hi := biot_on_product hw 0 (show 0 < (n:ℝ)+1 by positivity)
    exact ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_ball,dist_zero_right]; linarith)

theorem biot_mass {ω : Plane → ℝ} (hw : Integrable ω volume)
    (x : Plane) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (biot ω) (ball x R) volume ∧
    (∫ z in ball x R, ‖biot ω z‖) ≤ (∫ y, |ω y|) * (3 * Real.pi * R) := by
  let μ := volume.restrict (ball x R)
  let F := fun p : Plane × Plane => ω p.2 • biotKernel (p.1-p.2)
  have hi : Integrable F (μ.prod volume) := biot_on_product hw x hR
  have hg := hw.abs.mul_const (3*Real.pi*R)
  have hs : ∀ y, (∫ z, ‖F (z,y)‖ ∂μ) ≤ |ω y| * (3*Real.pi*R) :=
    fun y => (kernel_slice ω x y hR).2
  refine ⟨hi.integral_prod_left,?_⟩
  have hle : (∫ z, ‖biot ω z‖ ∂μ) ≤ ∫ z, ∫ y, ‖F (z,y)‖ ∂volume ∂μ :=
    integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
      (fun z => norm_integral_le_integral_norm (fun y => F (z,y)))
  rw [integral_integral_swap (f := fun z y => ‖F (z,y)‖) hi.norm] at hle
  apply hle.trans
  rw [← integral_mul_const]
  exact integral_mono hi.norm.integral_prod_right hg hs

end ExteriorFlow
