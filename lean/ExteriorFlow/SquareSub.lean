-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm

/-! # Subtracting square-integrable time dependent fluxes -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem square_control_add {Ω : Region} {F G : FluxPath}
    (hf : SquareControl Ω F) (hg : SquareControl Ω G) : SquareControl Ω (F+G) := by
  intro T hT
  obtain ⟨f, hfi, hfb⟩ := hf T hT
  obtain ⟨g, hgi, hgb⟩ := hg T hT
  refine ⟨fun t => (f t + g t) + (f t + g t),
    (hfi.add hgi).add (hfi.add hgi), ?_⟩
  filter_upwards [hfb, hgb] with t htF htG
  change MemLp (F t + G t) 2 (volume.restrict Ω) ∧
    size Ω 2 (F t + G t) ^ 2 ≤ (f t + g t) + (f t + g t)
  refine ⟨htF.1.add htG.1, ?_⟩
  have htri : size Ω 2 (F t + G t) ≤ size Ω 2 (F t) + size Ω 2 (G t) := by
    unfold size
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    rw [htwo]
    exact lpNorm_add_le htF.1 (by norm_num)
  calc
    size Ω 2 (F t + G t) ^ 2 ≤ (size Ω 2 (F t) + size Ω 2 (G t)) ^ 2 :=
      pow_le_pow_left₀ (size_nonneg Ω 2 (F t + G t)) htri 2
    _ ≤ (f t + g t) + (f t + g t) := by
      nlinarith only [htF.2, htG.2, sq_nonneg (size Ω 2 (F t) - size Ω 2 (G t))]

theorem square_control_sub {Ω : Region} {F G : FluxPath}
    (hf : SquareControl Ω F) (hg : SquareControl Ω G) : SquareControl Ω (F-G) := by
  rw [sub_eq_add_neg]
  apply square_control_add hf
  intro T hT
  obtain ⟨g, hgi, hgb⟩ := hg T hT
  refine ⟨g, hgi, ?_⟩
  filter_upwards [hgb] with t ht
  change MemLp (-(G t)) 2 (volume.restrict Ω) ∧ size Ω 2 (-(G t)) ^ 2 ≤ g t
  refine ⟨ht.1.neg, ?_⟩
  simpa only [size, lpNorm_neg] using ht.2

end ExteriorFlow
