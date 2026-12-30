-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.TransportGradient
public import ExteriorFlow.TestForm

/-! # Fixed tests away from the shrinking obstacle -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

def liftedTest (r : ℝ) (z : Plane) (ψ : Field) : Field :=
  zoomField r⁻¹ (-(r • z)) ψ

def lapTest (ψ : Field) (x : Plane) :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y (basis i)) x (basis i)

def localL2 (u : Field) : Prop :=
  ∀ R > 0, MemLp u 2 (volume.restrict (Metric.ball 0 R))

theorem test_univ {Ω : Region} {φ : Field} (h : test Ω φ) : test univ φ :=
  ⟨h.1,h.2.1,subset_univ _,h.2.2.2⟩

theorem lifted_value {r : ℝ} (hr : 0 < r) (z : Plane) (ψ : Field) (x : Plane) :
    liftedTest r z ψ (stretch r z x) = r⁻¹ • ψ x := by
  simp [liftedTest,zoomField,stretch,smul_add,inv_smul_smul₀ hr.ne']

end ExteriorFlow
