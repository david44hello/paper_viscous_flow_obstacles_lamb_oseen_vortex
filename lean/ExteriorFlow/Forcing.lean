-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Stress tensor and pointwise estimates for the truncated vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

def forcingSize (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v : PathField) (A t : ℝ) : ℝ :=
  size Ω 2 (flux χ α v t) + |α| * A / (1+t)

/-- The squared form of two-dimensional interpolation. -/
def Ladyzhenskaya (Ω : Region) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ u, formSpace Ω u →
    MemLp u 4 (volume.restrict Ω) ∧
    size Ω 4 u ^ 2 ≤ B * size Ω 2 u * size Ω 2 (grad Ω u)

end ExteriorFlow
