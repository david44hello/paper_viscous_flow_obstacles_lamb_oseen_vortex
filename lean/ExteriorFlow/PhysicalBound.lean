-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.VortexBound
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds
public import ExteriorFlow.BiotBounds

/-! # Uniform positive-time velocity bound for the uncut vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem oseen_sup {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) (x : Plane) :
    ‖oseen t x‖ ≤ 1 + 1 / (8 * Real.pi * s) := by
  have ht' : 0 < t := lt_of_lt_of_le hs ht
  have hp : 0 < 8 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hds : 0 < 8 * Real.pi * s := mul_pos hp hs
  have hdt : 0 < 8 * Real.pi * t := mul_pos hp ht'
  rcases le_total ‖x‖ 1 with hx | hx
  · calc
      ‖oseen t x‖ ≤ ‖x‖ / (8 * Real.pi * t) := oseen_norm_bound t ht' x
      _ ≤ 1 / (8 * Real.pi * s) := by
        rw [div_le_div_iff₀ hdt hds]
        exact mul_le_mul hx (mul_le_mul_of_nonneg_left ht hp.le) hds.le zero_le_one
      _ ≤ 1 + 1 / (8 * Real.pi * s) := le_add_of_nonneg_left zero_le_one
  · calc
      ‖oseen t x‖ ≤ ‖x‖⁻¹ := vortex_tail ht' x
      _ ≤ 1 := by
        rw [← one_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hx), one_mul]
        exact hx
      _ ≤ 1 + 1 / (8 * Real.pi * s) :=
        le_add_of_nonneg_right (div_nonneg zero_le_one hds.le)

end ExteriorFlow
