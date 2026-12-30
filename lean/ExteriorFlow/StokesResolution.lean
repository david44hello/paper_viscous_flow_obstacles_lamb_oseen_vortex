-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.SpectralUse
public import ExteriorFlow.BandTest

/-! # Application of the spectral theorem to the projected test and heat estimates -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {S P : ℝ → Field → Field}

theorem stokes_resolution (ho : IsOpen Ω) (h : StokesCalculus Ω S P) :
    StokesSpectral Ω S P := by
  refine ⟨h.heat,fun _ hf _ ht => heat_contraction h hf ht,fun _ hf => heat_decay h hf,?_⟩
  intro f hf l hl
  obtain ⟨μ,hμ,hpos,hm,hg,_,hP⟩ := h.spectral _ hf.1
  obtain ⟨hlow,hlo,hhi,hD,hpair⟩ := hP l hl
  obtain ⟨hsum,h₁,h₂⟩ := spectral_bands hpos (hg hf).1 hl
  exact ⟨hlow.1,by rw [hm,hlo,hhi,hsum],by rw [hhi,(hg hf).2]; exact h₂,
    normalized_band ho hf.1 hlow (hpair.trans hlo.symm) hl (by rw [hD,hlo]; exact h₁)⟩

end ExteriorFlow
