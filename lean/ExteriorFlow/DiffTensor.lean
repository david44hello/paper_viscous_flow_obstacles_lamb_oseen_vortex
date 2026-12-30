-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.EnergySkew

/-! # Continuity in the fourth norm passes to quadratic tensors -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem quadratic_sub_size_le {Ω : Region} {u w : Field}
    (hu : MemLp u 4 (volume.restrict Ω))
    (hw : MemLp w 4 (volume.restrict Ω)) :
    size Ω 2 (quadratic u - quadratic w) ≤
      size Ω 4 (u - w) * (size Ω 4 (u - w) + 2 * size Ω 4 w) := by
  let : ENNReal.HolderTriple 4 4 2 := four_four
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hfour : ENNReal.ofReal 4 = 4 := by norm_num
  have hd := hu.sub hw
  obtain ⟨h₁, b₁⟩ := tensor_estimate hd hu
  obtain ⟨h₂, b₂⟩ := tensor_estimate hw hd
  have hdiff : quadratic u - quadratic w =
      (fun x => tensor ((u - w) x) (u x)) +
      (fun x => tensor (w x) ((u - w) x)) := by
    funext x
    exact quadratic_sub_decomposition u w x
  have htri : size Ω 4 u ≤ size Ω 4 (u - w) + size Ω 4 w := by
    calc
      size Ω 4 u = size Ω 4 ((u - w) + w) := by rw [sub_add_cancel]
      _ ≤ size Ω 4 (u - w) + size Ω 4 w := by
        simp only [size, hfour]
        apply lpNorm_add_le <;> first | assumption | norm_num
  have hd0 := size_nonneg Ω 4 (u - w)
  rw [hdiff]
  simp only [size, htwo, hfour] at htri hd0 ⊢
  refine le_trans ?_ ((add_le_add b₁ b₂).trans ?_)
  · apply lpNorm_add_le <;> first | assumption | norm_num
  · refine (add_le_add (mul_le_mul_of_nonneg_left htri hd0) (le_refl _)).trans ?_
    exact le_of_eq (by ring)

theorem quadratic_continuous_at {Ω : Region} {v : PathField} {t : ℝ} (ht : 0 < t)
    (hm : ∀ s > 0, MemLp (v s) 4 (volume.restrict Ω))
    (hc : Tendsto (fun s => size Ω 4 (v s-v t)) (𝓝 t) (𝓝 0)) :
    Tendsto (fun s => size Ω 2 (quadratic (v s) - quadratic (v t))) (𝓝 t) (𝓝 0) := by
  have hconst : Tendsto (fun _ : ℝ => 2 * size Ω 4 (v t)) (𝓝 t)
      (𝓝 (2 * size Ω 4 (v t))) := tendsto_const_nhds
  have hlim := hc.mul (hc.add hconst)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun s =>
      size_nonneg Ω 2 (quadratic (v s) - quadratic (v t))
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact quadratic_sub_size_le (hm s hs) (hm t ht)

end ExteriorFlow
