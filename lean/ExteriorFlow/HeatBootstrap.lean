-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.KernelFatou
public import ExteriorFlow.HeatContinuity
public import ExteriorFlow.GaussianPowers

/-! # The time-zero heat estimate and the two endpoint spaces -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

variable {β : ℝ} {W : Vorticity} {F : PathField}

theorem heat_gain (hh : GaussianOperators) (he : ScalarHeat W F)
    (hw : LpPower 2 (-(1:ℝ)/2) W) (htr : InitialConvolution β W)
    {p q : ℝ≥0∞} {b : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤) (hk : -1 < kernelPower p q)
    (hb : -1 < b) (hf : LpPower p b F) (hs : kernelPower p q+b+1 = recip q-1) :
    LpPower q (recip q-1) W := by
  obtain ⟨K,hK,hest⟩ := from_initial_time hh he hw htr hp hpq hk hb hf
  obtain ⟨M,hM,hg⟩ := gaussian_lp (hp.trans hpq) hq
  have hpos := core_positive hk hb zero_lt_one
  refine ⟨K * coreIntegral (kernelPower p q) b 1 + (|β| + 1) * M, by positivity, ?_⟩
  intro t ht
  obtain ⟨hm,he'⟩ := hest _ ht
  obtain ⟨hgauss,hgauss'⟩ := hg t ht
  have hscale : coreIntegral (kernelPower p q) b t =
      t^(recip q-1) * coreIntegral (kernelPower p q) b 1 := by
    unfold coreIntegral
    rw [scale_beta ht,hs]
  rw [hscale] at he'
  rw [← sub_add_cancel (W t) (β • gaussian t)]
  refine ⟨hm.add (hgauss.const_smul β),(lpNorm_add_le hm (hp.trans hpq)).trans ?_⟩
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,add_mul]
  refine add_le_add (he'.trans_eq (by ring)) ?_
  rw [mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hgauss' lpNorm_nonneg (by positivity)

theorem unif_one_of_power (h : LpPower 1 0 W) : UniformL1 W := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  intro t ht
  obtain ⟨hm,hb⟩ := h _ ht
  rw [Real.rpow_zero,mul_one,lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) hm.aestronglyMeasurable] at hb
  simpa only [ENNReal.toReal_one,inv_one,Real.rpow_one,Real.norm_eq_abs] using hb

theorem heat_top (hh : GaussianOperators) (he : ScalarHeat W F)
    (hw : LpPower 2 (-(1:ℝ)/2) W)
    (hf : LpPower (8/3) (-(9:ℝ)/8) F) {t : ℝ} (ht : 0 < t) :
    MemLp (W t) ⊤ volume := by
  have hp : (1:ℝ≥0∞) ≤ 8/3 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have hk : -1 < kernelPower (8/3) ⊤ := by norm_num [kernelPower,recip]
  obtain ⟨_,_,h⟩ := source_bound hh he hw hp le_top hk hf
  obtain ⟨C,hC,hf⟩ := hf
  let s := t/2
  have hs : 0 < s := half_pos ht
  have hst : s < t := half_lt_self ht
  let D := C*s^(-(9:ℝ)/8)
  have hu (r : ℝ) (hr : r ∈ Ioo s t) : lpNorm (F r) (8/3) volume ≤ D :=
    (hf r (hs.trans hr.1)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs hr.1.le (by norm_num)) hC.le)
  obtain ⟨hm,_⟩ := h s t hs hst (fun _ => D) hu (short_kernel_cost hst hk D).1
  obtain ⟨_,_,hheat⟩ := hh.heat 2 ⊤ (by norm_num) le_top
  have he' := (hheat _ (sub_pos.mpr hst) _ (hw.finite hs)).1
  exact sub_add_cancel (W t) (heatAction (t-s) (W s)) ▸ hm.add he'

end ExteriorFlow
