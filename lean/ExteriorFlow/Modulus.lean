-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Majorants
public import ExteriorFlow.RescaleTime
public import ExteriorFlow.TimeContinuity

/-! # From a restarted Duhamel estimate to temporal control -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem time_control_of_source {Ω : Region} {χ : Plane → ℝ} {α A : ℝ}
    {v₀ : Field} {v : PathField} {S : ℝ → Field → Field}
    (ha : VortexEstimates Ω χ A) (hX : ∀ t > 0, formSpace Ω (v t))
    (hl : Ladyzhenskaya Ω) (hb : Bounded Ω v)
    (hd : SourceEstimates Ω χ α v₀ v S A) :
    TimeControl Ω v := by
  obtain ⟨K,hK,_,hk⟩ := stress_majorant ha hX hl α v₀
  obtain ⟨B,hB,hf⟩ := large_force_decay hb hK hk
  obtain ⟨N,hN,_,hy⟩ := hb
  let D := max N B
  have hD : 0 < D := lt_max_of_lt_left hN
  have h₁ : ∀ t ≥ 1, t * enstrophy Ω v t ≤ D :=
    fun t ht => (hy t ht).trans (le_max_left _ _)
  have h₂ : ∀ t ≥ 1, Real.sqrt t * forcingSize Ω χ α v A t ≤ D :=
    fun t ht => (hf t ht).trans (le_max_right _ _)
  refine ⟨Real.sqrt D + 2*D,by positivity,?_⟩
  intro t ht s hs
  rcases hs.eq_or_lt with e | h
  · subst s
    simp [l2dist,size,lpNorm]
  have hpos := sub_pos.mpr h
  have hh := (hd.restart t ht (s-t) hpos).2.trans
    (time_modulus hD h₁ h₂ t (s-t) ht hpos)
  rw [add_sub_cancel] at hh
  exact hh

end ExteriorFlow
