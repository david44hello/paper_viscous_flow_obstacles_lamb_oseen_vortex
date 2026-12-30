-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Regularity of weighted energy and dissipation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem one_le_weight {x : ℝ} (hx : 0 ≤ x) : 1 ≤ weight x := by
  simpa [weight] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x by linarith)

private theorem weight_pos {x : ℝ} (hx : 0 ≤ x) : 0 < weight x := by
  linarith [one_le_weight hx]

private theorem weight_sq {x : ℝ} (hx : 0 ≤ x) : weight x ^ 2 = 1 + x := by
  exact Real.sq_sqrt (by linarith : 0 ≤ 1 + x)

private theorem inv_weight_dist_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    dist (1 / weight x) (1 / weight y) ≤ dist x y := by
  have hy := hx.trans hxy
  have h1x := one_le_weight hx
  have h1y := one_le_weight hy
  have hpx := weight_pos hx
  have hpy := weight_pos hy
  have hw : weight x ≤ weight y :=
    Real.sqrt_le_sqrt (add_le_add_right hxy 1)
  have hp : 1 ≤ weight x * weight y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1x) (sub_nonneg.mpr h1y)]
  rw [Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hpx hw)),
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  calc
    1 / weight x - 1 / weight y =
        (weight y - weight x) / (weight x * weight y) := by
      field_simp
    _ ≤ weight y - weight x := div_le_self (sub_nonneg.mpr hw) hp
    _ ≤ y - x := by
      nlinarith [weight_sq hx, weight_sq hy,
        mul_nonneg (sub_nonneg.mpr hw)
          (show 0 ≤ weight y + weight x - 1 by linarith)]

private theorem inv_weight_ac {t : ℝ} (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (fun x => 1 / weight x) 0 t := by
  have hl : LipschitzOnWith 1 (fun x => 1 / weight x) (uIcc 0 t) := by
    rw [uIcc_of_le ht, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul]
    rcases le_total x y with hxy | hyx
    · exact inv_weight_dist_le hx.1 hxy
    · rw [dist_comm, dist_comm x y]
      exact inv_weight_dist_le hy.1 hyx
  exact hl.absolutelyContinuousOnInterval

private theorem ae_eq_of_Iic_integrals {μ : Measure ℝ} [SigmaFinite μ]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfull : (∫ x, f x ∂μ) = ∫ x, g x ∂μ)
    (hIic : ∀ u : ℝ, (∫ x in Iic u, f x ∂μ) = ∫ x in Iic u, g x ∂μ) :
    f =ᵐ[μ] g := by
  have hgen : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (range (Iic : ℝ → Set ℝ)) := by
    change borel ℝ = _
    rw [borel_eq_generateFrom_Iic]
  have hpi : IsPiSystem (range (Iic : ℝ → Set ℝ)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    refine ⟨min x y, ?_⟩
    ext z
    simp [le_min_iff]
  have hall : ∀ s : Set ℝ, MeasurableSet s →
      (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic s hs =>
      obtain ⟨u, rfl⟩ := hs
      exact hIic u
    | compl s hs ih =>
      have h := (integral_add_compl hs hf).trans
        (hfull.trans (integral_add_compl hs hg).symm)
      rw [ih] at h
      exact add_left_cancel h
    | iUnion s hd hs ih =>
      rw [integral_iUnion hs hd hf.integrableOn,
        integral_iUnion hs hd hg.integrableOn]
      exact tsum_congr ih
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intros
    exact hf.integrableOn
  · intros
    exact hg.integrableOn
  · intro s hs _
    exact hall s hs

private theorem primitive_ac {k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hk : IntervalIntegrable k volume 0 t) :
    AbsolutelyContinuousOnInterval
      (fun x => ∫ r in (0 : ℝ)..x, k r) 0 t := by
  have hmem : (0 : ℝ) ∈ uIcc 0 t := by
    rw [uIcc_of_le ht]
    exact ⟨le_rfl, ht⟩
  exact hk.absolutelyContinuousOnInterval_intervalIntegral hmem

private theorem primitive_ae_hasDerivAt {k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hk : IntervalIntegrable k volume 0 t) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 t),
      HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, k r) (k x) x := by
  let F : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, k r
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    primitive_ac ht hk
  have hint : ∀ u ∈ Icc 0 t,
      (∫ x in Ioc 0 u, deriv F x) = ∫ x in Ioc 0 u, k x := by
    intro u hu
    have hku : IntervalIntegrable k volume 0 u := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).2
      exact hk.1.mono_set (Ioc_subset_Ioc le_rfl hu.2)
    have hFu : AbsolutelyContinuousOnInterval F 0 u :=
      primitive_ac hu.1 hku
    rw [← intervalIntegral.integral_of_le hu.1,
      ← intervalIntegral.integral_of_le hu.1, hFu.integral_deriv_eq_sub]
    simp [F]
  have heq : deriv F =ᵐ[volume.restrict (Ioc 0 t)] k := by
    apply ae_eq_of_Iic_integrals
    · exact hF.intervalIntegrable_deriv.1
    · exact hk.1
    · exact hint t ⟨ht, le_rfl⟩
    · intro u
      have hi : Iic u ∩ Ioc 0 t = Ioc 0 (min t u) := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
        tauto
      rw [Measure.restrict_restrict measurableSet_Iic, hi]
      by_cases hu : 0 ≤ min t u
      · exact hint _ ⟨hu, min_le_left _ _⟩
      · simp [Ioc_eq_empty_of_le (not_le.mp hu).le]
  have hd : ∀ᵐ x ∂volume, x ∈ Icc 0 t → DifferentiableAt ℝ F x := by
    simpa only [uIcc_of_le ht, ae_restrict_iff' measurableSet_Icc] using
      hF.ae_differentiableAt
  have he : ∀ᵐ x ∂volume, x ∈ Ioc 0 t → deriv F x = k x :=
    (ae_restrict_iff' measurableSet_Ioc).mp heq
  change ∀ᵐ x ∂volume.restrict (Ioo 0 t), HasDerivAt F (k x) x
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hd, he] with x hdx hex
  intro hx
  rw [← hex ⟨hx.1, hx.2.le⟩]
  exact (hdx ⟨hx.1.le, hx.2.le⟩).hasDerivAt

private theorem weighted_primitive_ac {k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hk : IntervalIntegrable k volume 0 t) :
    AbsolutelyContinuousOnInterval
      (fun x => (∫ r in (0 : ℝ)..x, k r) / weight x) 0 t ∧
    (∀ᵐ x ∂volume.restrict (Ioo 0 t),
      HasDerivAt (fun u => (∫ r in (0 : ℝ)..u, k r) / weight u)
        (k x / weight x - ((∫ r in (0 : ℝ)..x, k r) / weight x) /
          (2 * (1 + x))) x) := by
  constructor
  · have hmul : AbsolutelyContinuousOnInterval
        (fun x => (∫ r in (0 : ℝ)..x, k r) * (1 / weight x)) 0 t :=
      (primitive_ac ht hk).mul (inv_weight_ac ht)
    simpa only [div_eq_mul_inv, one_mul] using hmul
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      primitive_ae_hasDerivAt ht hk] with x hx hprim
    have hx0 : 0 ≤ x := hx.1.le
    have hw0 : weight x ≠ 0 := (weight_pos hx0).ne'
    have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 x :=
      (hasDerivAt_id' x).const_add 1
    have hw : HasDerivAt weight (1 / (2 * weight x)) x :=
      ha.sqrt (show 1 + x ≠ 0 by linarith)
    convert hprim.div hw hw0 using 1
    rw [← weight_sq hx0]
    field_simp

theorem averages_ac {n y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hn : ContinuousOn n (Icc 0 t)) (hy : IntervalIntegrable y volume 0 t) :
    AbsolutelyContinuousOnInterval (past n) 0 t ∧
    AbsolutelyContinuousOnInterval (diss y) 0 t ∧
    (∀ᵐ r ∂volume.restrict (Ioo 0 t),
      HasDerivAt (past n) ((n r - past n r / 2) / (1 + r)) r ∧
      HasDerivAt (diss y) (y r - diss y r / (2 * (1 + r))) r) := by
  have hw : Continuous weight := by
    unfold weight
    fun_prop
  have hn' : IntervalIntegrable (fun r => n r / weight r) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hn.div hw.continuousOn fun r hr => (weight_pos hr.1).ne'
  have hy' : IntervalIntegrable (fun r => weight r * y r) volume 0 t := by
    simpa only [mul_comm] using hy.mul_continuousOn hw.continuousOn
  obtain ⟨hp, hp'⟩ := weighted_primitive_ac ht hn'
  obtain ⟨hd, hd'⟩ := weighted_primitive_ac ht hy'
  refine ⟨hp, hd, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hp', hd'] with r hr hpr hdr
  have hr0 : 0 ≤ r := hr.1.le
  have hwr : weight r ≠ 0 := (weight_pos hr0).ne'
  change HasDerivAt (past n)
    (n r / weight r / weight r - past n r / (2 * (1 + r))) r at hpr
  change HasDerivAt (diss y)
    (weight r * y r / weight r - diss y r / (2 * (1 + r))) r at hdr
  constructor
  · convert hpr using 1
    rw [← weight_sq hr0]
    field_simp
  · rw [show weight r * y r / weight r = y r by field_simp] at hdr
    exact hdr

theorem averages_nonneg {n y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hn : ∀ r ≥ 0, 0 ≤ n r) (hy : ∀ r ≥ 0, 0 ≤ y r) :
    0 ≤ past n t ∧ 0 ≤ diss y t := by
  constructor
  · unfold past
    apply div_nonneg _ (weight_pos ht).le
    apply intervalIntegral.integral_nonneg ht
    intro r hr
    exact div_nonneg (hn r hr.1) (weight_pos hr.1).le
  · unfold diss
    apply div_nonneg _ (weight_pos ht).le
    apply intervalIntegral.integral_nonneg ht
    intro r hr
    exact mul_nonneg (weight_pos hr.1).le (hy r hr.1)

end ExteriorFlow
