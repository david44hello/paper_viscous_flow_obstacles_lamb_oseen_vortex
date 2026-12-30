-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm

/-! # Convection of a solenoidal difference and a scalar Young bound -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem difference_arithmetic {d g y b t A B : ℝ}
    (_hd : 0 ≤ d) (_hg : 0 ≤ g) (_hy : 0 ≤ y) (_ht : 0 ≤ t)
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h : b/2 + g^2 ≤ B*d*g*y + A/(1+t)*d^2) :
    b ≤ ((B^2 + 2*A)*y^2 + (B^2+2*A)/(1+t))*d^2 := by
  calc
    b ≤ 2 * (B*d*g*y + A/(1+t)*d^2) - 2*g^2 := by
      linarith only [h]
    _ ≤ 2 * (B*d*g*y + A/(1+t)*d^2) - 2*g^2 +
        ((g - B*d*y)^2 + g^2 + (2*A*y^2 + B^2/(1+t))*d^2) := by
      exact le_add_of_nonneg_right (by positivity)
    _ = ((B^2 + 2*A)*y^2 + (B^2+2*A)/(1+t))*d^2 := by
      ring

theorem quadratic_sub_decomposition (u w : Field) (x : Plane) :
    quadratic u x - quadratic w x =
      tensor (u x - w x) (u x) + tensor (w x) (u x - w x) := by
  ext ij
  change u x ij.1 * u x ij.2 - w x ij.1 * w x ij.2 =
    (u x ij.1 - w x ij.1) * u x ij.2 +
      w x ij.1 * (u x ij.2 - w x ij.2)
  ring

end ExteriorFlow
