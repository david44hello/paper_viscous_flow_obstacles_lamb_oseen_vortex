-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.SpectralUse
public import ExteriorFlow.Pairing

/-! # Injectivity from the positive support of the spectral measure -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem positive_stokes_image {Ω : Region} {S P : ℝ → Field → Field} {u a : Field}
    (hs : SpectralVector Ω S P u) (ha : stokesGraph Ω u a) (hu : 0 < size Ω 2 u) :
    0 < size Ω 2 a := by
  obtain ⟨μ,hμ,hpos,hm,hg,_⟩ := hs
  obtain ⟨hi,he⟩ := hg ha.1
  have hn : 0 < ∫ x : ℝ, x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun x hx => hx.le) hi).mpr
    have eq : Function.support (fun x : ℝ => x) =ᵐ[μ] univ := by
      filter_upwards [hpos] with x hx
      simp [hx.ne']
    rw [measure_congr eq]
    exact pos_of_ne_zero fun h => (sq_pos_of_pos hu).ne' (hm.trans (by simp [Measure.real,h]))
  have h := stokes_pairing ha
  rw [he] at h
  rcases (size_nonneg Ω 2 a).eq_or_lt with hz | hp
  · rw [← hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    exact False.elim ((sq_pos_of_pos hn).not_ge h)
  · exact hp

end ExteriorFlow
