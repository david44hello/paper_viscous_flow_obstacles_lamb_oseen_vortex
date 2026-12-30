-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.VortexBound

/-! # Velocity error in every finite Lp space -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem lp_correction {Ω : Region} {χ : Plane → ℝ} (hχ : Cutoff Ω χ)
    {α : ℝ} {v : PathField} {p : ℝ} (hp : 2 ≤ p)
    (hv : ∀ t ≥ 1, MemLp (v t) (ENNReal.ofReal p) (volume.restrict Ω)) :
    (∀ t ≥ 1, MemLp (err α (velocity χ α v) t) (ENNReal.ofReal p) (volume.restrict Ω)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 1, size Ω p (err α (velocity χ α v) t) ≤ size Ω p (v t) + K/t := by
  obtain ⟨C, hC, hbound⟩ := cutoff_lp_bound hχ p hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have herr (t : ℝ) :
      err α (velocity χ α v) t = v t + α • (truncated χ t - theta t) := by
    unfold err velocity
    rw [smul_sub, add_comm (α • truncated χ t) (v t), add_sub_assoc]
  constructor
  · intro t ht
    rw [herr t]
    exact (hv t ht).add ((hbound t ht).1.const_smul α)
  · refine ⟨|α| * C + 1, by positivity, ?_⟩
    intro t ht
    rw [herr t]
    obtain ⟨_, hsize⟩ := hbound t ht
    have hvt := hv t ht
    have hsmul :
        size Ω p (α • (truncated χ t - theta t)) =
          |α| * size Ω p (truncated χ t - theta t) := by
      unfold size
      rw [← Real.norm_eq_abs]
      exact lpNorm_const_smul _ _ _
    calc
      size Ω p (v t + α • (truncated χ t - theta t))
          ≤ size Ω p (v t) + size Ω p (α • (truncated χ t - theta t)) := by
            unfold size
            exact lpNorm_add_le hvt hp1
      _ = size Ω p (v t) + |α| * size Ω p (truncated χ t - theta t) := by
            rw [hsmul]
      _ ≤ size Ω p (v t) + |α| * (C / t) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsize (abs_nonneg α))
      _ ≤ size Ω p (v t) + (|α| * C + 1) / t := by
            rw [← mul_div_assoc]
            exact add_le_add le_rfl
              (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (by linarith))

end ExteriorFlow
