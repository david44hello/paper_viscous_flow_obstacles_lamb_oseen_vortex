-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.ForceNorm
public import ExteriorFlow.Existence
public import ExteriorFlow.Heat
public import ExteriorFlow.SlabUnion
public import ExteriorFlow.StokesYoung

/-! # The Stokes test from linear maximal regularity and the actual dual bound -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A B : ℝ} {v : PathField}

theorem interior_positive_time (hI : StokesInterior Ω) (hChain : StokesChain Ω)
    (hS : SupremumEstimate Ω) (hA : 0 < A) (hB : 0 < B)
    (hp : EnergyPath Ω v) (hc : FormContinuous Ω v)
    (hctl : SquareControl Ω (flux χ α v))
    (hfinite : ∀ r > 0, MemLp (flux χ α v r) 2 (volume.restrict Ω) ∧
      energySpace Ω (vortexForce χ α r))
    (he : LinearEquation Ω v (flux χ α v) (vortexForce χ α))
    (hbound : LocalControl Ω (flux χ α v) (vortexForce χ α) (size Ω 2))
    (hforce : ∀ r > 0, MemLp (v r) ⊤ (volume.restrict Ω) →
      ∀ φ, test Ω φ → |forcePair Ω (flux χ α v) (vortexForce χ α) r φ| ≤
        transportCost Ω α A B v r * size Ω 2 φ) :
    ∃ a, PositiveTime Ω v a := by
  obtain ⟨a,hstrong⟩ := hI.maximal _ _ _ hp hc hctl hfinite he hbound
  obtain ⟨K,hK,hK'⟩ := hS
  obtain ⟨C,hC,habs⟩ := absorb_background hA hB hK α
  refine ⟨a,⟨hc.1,?_,?_⟩,?_,⟨C,hC,?_⟩⟩
  · apply ae_from_positive_slabs
    intro s hs t ht
    obtain ⟨_,hw,_⟩ := hstrong s hs t ht
    exact hw.graph
  · intro s hs t ht
    obtain ⟨w,hw,_⟩ := hstrong s hs t ht
    exact ⟨hw.continuous,hw.operator,w,hw.derivative,hw.primitive⟩
  · intro s hs t ht
    obtain ⟨w,hw,_⟩ := hstrong s hs (t+1) (by linarith)
    exact (hChain _ _ _ _ _ (by linarith : s < t+1) hw).1.mono (by
      rw [uIcc_of_le ht,uIcc_of_le (by linarith : s ≤ t+1)]
      exact Icc_subset_Icc le_rfl (by linarith))
  · apply ae_from_positive_slabs
    intro s hs t ht
    obtain ⟨w,hw,hder⟩ := hstrong s hs t ht
    obtain ⟨_,hd⟩ := hChain _ _ _ _ _ ht hw
    filter_upwards [hw.graph,hder,hd,ae_restrict_mem measurableSet_Ioo] with r hg hD hE hr
    have hr' := hs.trans hr.1
    obtain ⟨hmem,hv⟩ := hK' _ _ hg
    have hM := cost_nonnegative (Ω := Ω) hA hB hr' α v
    have h := (le_abs_self _).trans (hD _ hM (hforce _ hr' hmem) _ hg.2.1)
    rw [dotIntegral_eq_inner hg.2.1.1 hg.2.1.1, real_inner_self_eq_norm_sq,
      norm_toLp_eq_size hg.2.1.1, ← hE] at h
    have hz := size_nonneg Ω 2 (a r)
    have hy := size_nonneg Ω 2 (grad Ω (v r))
    apply h.trans
    apply le_trans _ (habs r (size Ω 2 (v r)) (size Ω 2 (grad Ω (v r))) (size Ω 2 (a r))
      hr'.le (size_nonneg _ _ _) hy hz)
    unfold transportCost
    rw [add_mul]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hy) hz).trans_eq
        (by ring)
    · exact le_of_eq (by ring)

end ExteriorFlow
