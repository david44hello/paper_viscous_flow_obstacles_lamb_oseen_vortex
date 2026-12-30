-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LocalStokes
public import ExteriorFlow.BackgroundHeat
public import ExteriorFlow.Perturbation
public import ExteriorFlow.TestOrbit

/-! # Pairings with bounded advecting fields -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}

theorem advection_bound {u d : Field} {J : Plane → Matrix2} {M : ℝ}
    (hd : MemLp d 2 (volume.restrict Ω)) (hu : MemLp u ⊤ (volume.restrict Ω))
    (hj : MemLp J 2 (volume.restrict Ω)) (hM : lpNorm u ⊤ (volume.restrict Ω) ≤ M) :
    |advectionTest Ω d u J| ≤ M * size Ω 2 d * size Ω 2 J := by
  obtain ⟨hm,hb⟩ := tensor_estimate hd hu
  apply (pairing_bound hm hj).trans
  apply mul_le_mul_of_nonneg_right _ (size_nonneg _ _ _)
  unfold size
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, mul_comm M]
  exact hb.trans (mul_le_mul_of_nonneg_left hM lpNorm_nonneg)

theorem background_advection {d : Field} {J : Plane → Matrix2} {r : ℝ}
    (ha : VortexEstimates Ω χ A) (hr : 0 < r)
    (hd : MemLp d 2 (volume.restrict Ω)) (hj : MemLp J 2 (volume.restrict Ω)) :
    |advectionTest Ω d (truncated χ r) J| ≤ A / weight r * size Ω 2 d * size Ω 2 J := by
  have hm := (ha.local_fourth r hr.le).1.aestronglyMeasurable
  have hb := ha.uniform r hr.le
  apply advection_bound hd (memLp_top_of_bound hm _ hb) hj
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hm]
  have := ha.positive
  exact ENNReal.toReal_le_of_le_ofReal (by unfold weight; positivity)
    (eLpNormEssSup_le_of_ae_bound hb)

end ExteriorFlow
