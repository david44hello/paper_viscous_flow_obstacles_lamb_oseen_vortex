-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LinearKernels

/-! # A norm estimate for the forced part of a heat orbit -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

variable {W : Vorticity} {F : PathField} {p q : ℝ≥0∞} {b : ℝ}

theorem source_bound (hh : GaussianOperators) (he : ScalarHeat W F)
    (hw : LpPower 2 (-(1:ℝ)/2) W) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hk : -1 < kernelPower p q) (hf : LpPower p b F) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s t : ℝ), 0 < s → s < t → ∀ m : ℝ → ℝ,
    (∀ r ∈ Ioo s t, lpNorm (F r) p volume ≤ m r) →
    IntervalIntegrable (fun r => (t-r)^(kernelPower p q) * m r) volume s t →
    MemLp (W t - heatAction (t-s) (W s)) q volume ∧
    lpNorm (W t - heatAction (t-s) (W s)) q volume ≤
      K * ∫ r in s..t, (t-r)^(kernelPower p q) * m r := by
  obtain ⟨K,hK,h⟩ := hh.flux p q hp hpq hk
  refine ⟨K,hK,?_⟩
  intro s t hs ht m hm hi
  have hrep := hh.formula W F p b he hw hp hf s hs t ht
  have hF (r : ℝ) (hr : r ∈ Ioo s t) := And.intro (hf.finite (hs.trans hr.1)) (hm r hr)
  obtain ⟨hmem,hest⟩ := h s t hs ht F m hF hi (hrep.mono fun _ hx => hx.2.1)
  have heq : W t - heatAction (t-s) (W s) =ᵐ[volume] -integratedFlux s t F := by
    filter_upwards [hrep] with x hx
    simp only [Pi.sub_apply, Pi.neg_apply, integratedFlux,hx.2.2]
    ring
  refine ⟨(memLp_congr_ae heq).mpr hmem.neg,?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae heq, toReal_eLpNorm,lpNorm_neg]
  exact hest

theorem source_core (hh : GaussianOperators) (he : ScalarHeat W F)
    (hw : LpPower 2 (-(1:ℝ)/2) W) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hk : -1 < kernelPower p q) (hb : -1 < b) (hf : LpPower p b F)
    (hcore : ∀ s t : ℝ, 0 < s → s < t →
      (∫ r in s..t, (t-r)^(kernelPower p q) * r^b) ≤ coreIntegral (kernelPower p q) b t) :
    ∃ L : ℝ, 0 < L ∧ ∀ s > 0, ∀ t > s,
    MemLp (W t - heatAction (t-s) (W s)) q volume ∧
    lpNorm (W t - heatAction (t-s) (W s)) q volume ≤ L * coreIntegral (kernelPower p q) b t := by
  obtain ⟨K,hK,h⟩ := source_bound hh he hw hp hpq hk hf
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨K*C,by positivity,?_⟩
  intro s hs t ht
  have hi := (core_integrable hk hb (hs.trans ht)).mono_set
    (show uIcc s t ⊆ uIcc 0 t by
      rw [uIcc_of_le ht.le,uIcc_of_le (hs.trans ht).le]
      exact Icc_subset_Icc hs.le le_rfl)
  have hmul : (fun r => (t-r)^(kernelPower p q) * (C * r^b)) =
      (fun r => C * ((t-r)^(kernelPower p q) * r^b)) := by funext r; ring
  obtain ⟨hm,hb'⟩ := h s t hs ht (fun r => C*r^b)
    (fun r hr => (hf _ (hs.trans hr.1)).2) (by rw [hmul]; exact hi.const_mul C)
  rw [hmul,intervalIntegral.integral_const_mul,← mul_assoc] at hb'
  exact ⟨hm,hb'.trans (mul_le_mul_of_nonneg_left (hcore s t hs ht) (by positivity))⟩

end ExteriorFlow
