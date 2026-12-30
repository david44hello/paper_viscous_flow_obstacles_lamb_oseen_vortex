-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.ShiftControl
public import ExteriorFlow.StrongLinear
public import ExteriorFlow.OrbitDerivative

/-! # Quadratic form differentiation from the Stokes graph -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {v a : PathField} {w : TimeDerivative Ω} {s t : ℝ}

private theorem form_support {u f b : Field} (hu : stokesGraph Ω u b) (hf : formSpace Ω f) :
    size Ω 2 (grad Ω u)^2 - size Ω 2 (grad Ω f)^2 ≤
      2 * inner ℝ (inL2 Ω b) (inL2 Ω u - inL2 Ω f) := by
  have h₁ := (grad_of_exists hu.1.2.1).1
  have h₂ := (grad_of_exists hf.2.1).1
  rw [inner_sub_right,test_l2_class hu.2.1.1 hu.1.1.1,test_l2_class hu.2.1.1 hf.1.1,
    hu.2.2 _ hu.1,hu.2.2 _ hf,dotIntegral_eq_inner h₁ h₁,
    real_inner_self_eq_norm_sq,norm_toLp_eq_size h₁]
  have hle := (le_abs_self _).trans (pairing_bound h₁ h₂)
  nlinarith only [hle,sq_nonneg (size Ω 2 (grad Ω u) - size Ω 2 (grad Ω f))]

private theorem within_slab {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (h : IntervalIntegrable f volume s t) {l r : ℝ} (hl : l ∈ Icc s t) (hr : r ∈ Icc s t) :
    IntervalIntegrable f volume l r := by
  apply h.mono_set
  rw [uIcc_of_le (hl.1.trans hl.2)]
  exact uIcc_subset_Icc hl hr

private theorem derivative_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (b : E) {l r : ℝ} (h : l ≤ r)
    (hi : IntervalIntegrable f volume l r)
    (hi' : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume l r) :
    2 * ‖b‖ * ‖∫ x in l..r, f x‖ ≤
      (r - l) * ‖b‖^2 + ∫ x in l..r, ‖f x‖ ^ 2 := by
  have hc : IntervalIntegrable (fun _ => ‖b‖^2) volume l r := intervalIntegrable_const
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm h)
    (by positivity : 0 ≤ 2*‖b‖)).trans ?_
  have h₁ := intervalIntegral.integral_mono_on h (hi.norm.const_mul (2*‖b‖))
    (hc.add hi') (fun t _ => by nlinarith only [sq_nonneg (‖b‖ - ‖f t‖)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hc hi',
    intervalIntegral.integral_const,smul_eq_mul] at h₁
  exact h₁

private theorem norm_primitive_estimate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {w : ℝ → E} {l r : ℝ} (hl : l ∈ Icc s t) (hr : r ∈ Icc s t)
    (hi : IntervalIntegrable w volume s t)
    (hi' : IntervalIntegrable (fun x => ‖w x‖ ^ 2) volume s t)
    (b : E) :
    2 * ‖b‖ * ‖∫ x in l..r, w x‖ ≤
      |l-r| * ‖b‖^2 + |(∫ x in s..l, ‖w x‖^2) - ∫ x in s..r, ‖w x‖^2| := by
  have hs : s ∈ Icc s t := ⟨le_rfl,hl.1.trans hl.2⟩
  rcases le_total l r with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm,
      intervalIntegral.integral_interval_sub_left (within_slab hi' hs hr) (within_slab hi' hs hl)]
    exact (derivative_bound b h (within_slab hi hl hr) (within_slab hi' hl hr)).trans
      (add_le_add le_rfl (le_abs_self _))
  · rw [abs_of_nonneg (sub_nonneg.mpr h),intervalIntegral.integral_symm, norm_neg,
      intervalIntegral.integral_interval_sub_left (within_slab hi' hs hl) (within_slab hi' hs hr)]
    exact (derivative_bound b h (within_slab hi hr hl) (within_slab hi' hr hl)).trans
      (add_le_add le_rfl (le_abs_self _))

private theorem ac_form {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {y : ℝ → ℝ} {u f b : ℝ → E}
    (hst : s < t) (hy : ContinuousOn y (Icc s t))
    (hi : IntervalIntegrable f volume s t)
    (hi' : IntervalIntegrable (fun x => ‖f x‖^2) volume s t)
    (hb : IntervalIntegrable (fun x => ‖b x‖^2) volume s t)
    (hp : ∀ l ∈ Icc s t, ∀ r ∈ Icc s t, u r - u l = ∫ x in l..r, f x)
    (hg : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ l ∈ Icc s t,
      y r - y l ≤ 2 * inner ℝ (b r) (u r - u l)) :
    AbsolutelyContinuousOnInterval y s t := by
  apply ac_by_one_sided_increments hst hy
    (hi'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc) hb
  · filter_upwards [hg,ae_restrict_mem measurableSet_Ioo] with r hr hx
    intro l hl
    have hr' := Ioo_subset_Icc_self hx
    have h := hr l hl
    rw [hp l hl r hr'] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two).trans ?_)
    rw [← mul_assoc]
    exact norm_primitive_estimate hl hr' hi hi' (b r)
  · intro l hl r hr h
    have hs : s ∈ Icc s t := ⟨le_rfl,hst.le⟩
    apply sub_nonneg.mp
    rw [intervalIntegral.integral_interval_sub_left (within_slab hi' hs hr) (within_slab hi' hs hl)]
    exact intervalIntegral.integral_nonneg h fun x _ => sq_nonneg _

private theorem norm_time_square {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hst : s < t)
    (h : MemLp f 2 (volume.restrict (Icc s t))) :
    IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
  exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

private theorem form_derivative {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {y : ℝ → ℝ} {u f b : ℝ → E}
    (hst : s < t) (hy : AbsolutelyContinuousOnInterval y s t)
    (hi : IntervalIntegrable f volume s t)
    (hp : ∀ l ∈ Icc s t, ∀ r ∈ Icc s t, u r - u l = ∫ x in l..r, f x)
    (hg : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ l ∈ Icc s t,
      y r - y l ≤ 2 * inner ℝ (b r) (u r - u l)) :
    ∀ᵐ r ∂volume.restrict (Ioo s t), deriv y r / 2 = inner ℝ (f r) (b r) := by
  filter_upwards [hg,ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hy.ae_differentiableAt,
    ae_restrict_of_ae hi.ae_hasDerivAt_integral] with r h hr hyd hd
  rw [uIcc_of_le hst.le] at hyd hd
  have hrc := Ioo_subset_Icc_self hr
  have hn : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hv : HasDerivAt u (f r) r := by
    have hw := (hd hrc r hrc).const_add (u r)
    refine hw.congr_of_eventuallyEq ?_
    filter_upwards [hn] with l hl
    exact (sub_eq_iff_eq_add'.mp (hp r hrc l hl))
  have hmin : IsLocalMin (fun l => y l - 2 * inner ℝ (u l) (b r)) r := by
    filter_upwards [hn] with l hl
    have he := h l hl
    rw [real_inner_comm,inner_sub_left] at he
    change y r - 2 * inner ℝ (u r) (b r) ≤ y l - 2 * inner ℝ (u l) (b r)
    linarith only [he]
  have he := hmin.hasDerivAt_eq_zero ((hyd hrc).hasDerivAt.sub
    ((hv.inner ℝ (hasDerivAt_const r (b r))).const_mul 2))
  simp only [inner_zero_right,zero_add] at he
  linarith only [he]

theorem stokes_chain_rule (Ω : Region) : StokesChain Ω := by
  intro v a w s t hst h
  have hw : IntervalIntegrable w volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
    exact (h.derivative.integrable (by norm_num)).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hy : ContinuousOn (enstrophy Ω v) (Icc s t) := by
    refine (h.continuous.norm.pow 2).congr ?_
    intro r hr
    change size Ω 2 (grad Ω (v r)) ^ 2 = ‖inL2 Ω (grad Ω (v r))‖ ^ 2
    unfold inL2
    rw [dite_eq_left (grad_of_exists (h.form r hr).2.1).1,norm_toLp_eq_size]
  have hg : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ l ∈ Icc s t,
      enstrophy Ω v r - enstrophy Ω v l ≤
      2 * inner ℝ (inL2 Ω (a r)) (inL2 Ω (v r) - inL2 Ω (v l)) := by
    filter_upwards [h.graph] with r hr
    exact fun l hl => form_support hr (h.form l hl)
  have hac := ac_form hst hy hw (norm_time_square hst h.derivative)
    (norm_time_square hst h.operator) h.primitive hg
  exact ⟨hac,form_derivative hst hac hw h.primitive hg⟩

end ExteriorFlow
