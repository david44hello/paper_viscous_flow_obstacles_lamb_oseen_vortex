-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FromFields
public import ExteriorFlow.Forcing

/-! # Spatial fourth norms have integrable fourth power on each finite time interval -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem quartic_majorant {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field}
    {v : PathField} (hv : Solution Ω χ α v₀ v) (hL : Ladyzhenskaya Ω)
    (T : ℝ) (ht : 0 < T) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (v t) 4 (volume.restrict Ω) ∧
        size Ω 4 (v t)^4 ≤ g t := by
  obtain ⟨B, _, hB⟩ := hL
  have hp := solution_profiles hv
  have hc : ContinuousOn (energy Ω v) (Icc 0 T) :=
    hp.continuous.mono (fun _ h => h.1)
  obtain ⟨N, hN⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨fun t => B ^ 2 * N * enstrophy Ω v t, ?_, ?_⟩
  · exact (hp.locally_integrable T ht.le).const_mul (B ^ 2 * N)
  · have hs := hv.noSlip
    rw [ae_restrict_iff' measurableSet_Ioi] at hs
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hs] with t hst
    intro ht'
    obtain ⟨hm, hb⟩ := hB (v t) (hst ht'.1).1
    have hn : energy Ω v t ≤ N :=
      hN ⟨t, ⟨ht'.1.le, ht'.2.le⟩, rfl⟩
    refine ⟨hm, ?_⟩
    calc
      size Ω 4 (v t) ^ 4 = (size Ω 4 (v t) ^ 2) ^ 2 := by ring
      _ ≤ (B * size Ω 2 (v t) * size Ω 2 (grad Ω (v t))) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hb 2
      _ = B ^ 2 * energy Ω v t * enstrophy Ω v t := by
        simp only [energy, enstrophy, mul_pow]
      _ ≤ B ^ 2 * N * enstrophy Ω v t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
          (hp.grad_nonneg t ht'.1.le)

end ExteriorFlow
