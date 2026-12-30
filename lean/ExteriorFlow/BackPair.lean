-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Forcing
public import ExteriorFlow.LinearStokes
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing

/-! # A pointwise bound for the backward heat test -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem backward_bound {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v : PathField}
    {S : ℝ → Field → Field} {t r : ℝ} (ht : r < t) (hr : 0 ≤ r)
    (hs : HeatTesting Ω S) (ha : VortexEstimates Ω χ A)
    (hf : MemLp (flux χ α v r) 2 (volume.restrict Ω))
    {φ : Field} (hφ : formSpace Ω φ) :
    |backwardTest Ω S (flux χ α v) (vortexForce χ α) t φ r| ≤
      forcingSize Ω χ α v A r * size Ω 2 (grad Ω (S (t-r) φ)) := by
  have hS : formSpace Ω (S (t-r) φ) :=
    (hs.smooth φ hφ.1 (t-r) (sub_pos.mpr ht)).1
  have hflux := pairing_bound hf (grad_of_exists hS.2.1).1
  have hforce :
      dotIntegral Ω (vortexForce χ α r) (S (t-r) φ) =
        α * dotIntegral Ω (remainder χ r) (S (t-r) φ) := by
    simp only [vortexForce, dotIntegral, Pi.smul_apply, real_inner_smul_left,
      integral_const_mul]
  have hrem := mul_le_mul_of_nonneg_left
    (ha.remainder_dual r hr (S (t-r) φ) hS) (abs_nonneg α)
  rw [backwardTest, fieldPair, hforce]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  apply le_trans (add_le_add hflux hrem)
  unfold forcingSize
  apply le_of_eq
  ring

end ExteriorFlow
