-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.SpectralCalculus
public import ExteriorFlow.SpectralSmooth
public import ExteriorFlow.SpectralShort
public import ExteriorFlow.SpectralDecay
public import ExteriorFlow.SpectralCut
public import ExteriorFlow.LinearDecay

/-! # Semigroup estimates from the measure of each vector -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {S P : ℝ → Field → Field}

theorem spectral_testing (h : StokesCalculus Ω S P) : HeatTesting Ω S := by
  refine ⟨?_,?_,?_,h.variation⟩
  · intro f hf t ht
    obtain ⟨μ,hμ,hp,hm,_,hb,_⟩ := h.spectral _ hf
    obtain ⟨hX,_,he,_⟩ := hb t ht
    refine ⟨hX,?_⟩
    apply (sq_le_sq₀ (size_nonneg _ _ _)
      (div_nonneg (size_nonneg _ _ _) (Real.sqrt_nonneg _))).mp
    rw [he,div_pow,Real.sq_sqrt ht.le,hm]
    exact (spectral_smoothing hp ht).2.1
  · intro f hf t ht
    obtain ⟨μ,hμ,hp,_,hg,hb,_⟩ := h.spectral _ hf.1
    apply (sq_le_sq₀ (size_nonneg _ _ _) (size_nonneg _ _ _)).mp
    rw [(hb t ht).2.2.1,(hg hf).2]
    exact (spectral_smoothing hp ht).2.2 (hg hf).1
  · intro f hf t ht
    obtain ⟨μ,hμ,hp,_,hg,hb,_⟩ := h.spectral _ hf.1
    apply (sq_le_sq₀ (size_nonneg _ _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _ _ _))).mp
    rw [(hb t ht).2.2.2,mul_pow, Real.sq_sqrt ht.le,(hg hf).2]
    exact spectral_increment hp (hg hf).1 ht

theorem heat_contraction (h : StokesCalculus Ω S P) {f : Field} (hf : energySpace Ω f)
    {t : ℝ} (ht : 0 ≤ t) : size Ω 2 (S t f) ≤ size Ω 2 f := by
  rcases ht.eq_or_lt with he|hp
  · subst t
    apply le_of_eq
    unfold size
    rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae (h.heat.initial _ hf)]
  obtain ⟨μ,hμ,hpos,hm,_,hb,_⟩ := h.spectral _ hf
  apply (sq_le_sq₀ (size_nonneg _ _ _) (size_nonneg _ _ _)).mp
  rw [(hb t hp).2.1,hm]
  exact (spectral_smoothing hpos hp).1

theorem heat_decay (h : StokesCalculus Ω S P) {f : Field} (hf : energySpace Ω f) :
    Tendsto (fun t => size Ω 2 (S t f)) atTop (𝓝 0) := by
  obtain ⟨μ,hμ,hpos,_,_,hb,_⟩ := h.spectral _ hf
  apply decay_from_squares (fun t => size_nonneg _ _ _)
  apply (spectral_decay hpos).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (hb t ht).2.1.symm

end ExteriorFlow
