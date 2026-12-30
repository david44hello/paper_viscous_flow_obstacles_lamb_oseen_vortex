-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.ProjectionPair
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress

/-! # Algebra of quadratic transport tested against a difference -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem mixed_mem {Ω : Region} {u v : Field}
    (hu : MemLp u 4 (volume.restrict Ω)) (hv : MemLp v 4 (volume.restrict Ω)) :
    MemLp (mixed u v) 2 (volume.restrict Ω) := by
  let := four_four
  exact (tensor_estimate hu hv).1

theorem quadratic_difference_pair {Ω : Region} {u v : Field} {G : Plane → Matrix2}
    (hu : MemLp u 4 (volume.restrict Ω)) (hv : MemLp v 4 (volume.restrict Ω))
    (hg : MemLp G 2 (volume.restrict Ω)) :
    dotIntegral Ω (quadratic u - quadratic v) G =
    dotIntegral Ω (mixed (u-v) u) G + dotIntegral Ω (mixed v (u-v)) G := by
  have hsplit : quadratic u - quadratic v =
      mixed (u-v) u + mixed v (u-v) := by
    ext x ij
    change u x ij.1 * u x ij.2 - v x ij.1 * v x ij.2 =
      (u x ij.1 - v x ij.1) * u x ij.2 +
        v x ij.1 * (u x ij.2 - v x ij.2)
    ring
  have h₁ := mixed_mem (hu.sub hv) hu
  have h₂ := mixed_mem hv (hu.sub hv)
  rw [hsplit, dotIntegral_eq_inner (h₁.add h₂) hg,
    dotIntegral_eq_inner h₁ hg, dotIntegral_eq_inner h₂ hg,
    ← inner_add_left]; rfl

theorem quadratic_norm {Ω : Region} {u : Field} (hu : MemLp u 4 (volume.restrict Ω)) :
    size Ω 2 (quadratic u) ≤ size Ω 4 u ^ 2 := by
  let := four_four
  have h₂ : ENNReal.ofReal 2 = 2 := by norm_num
  have h₄ : ENNReal.ofReal 4 = 4 := by norm_num
  unfold size
  rw [h₂, h₄, pow_two]
  exact (tensor_estimate hu hu).2

end ExteriorFlow
