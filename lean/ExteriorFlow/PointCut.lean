-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.FixedTests
public import ExteriorFlow.PerpAdmissible

/-! # Removing one point from a spatial test by a stream cutoff -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

/-- A compactly supported stream function for a solenoidal planar test. -/
def StreamPotential : Prop := ∀ ψ, test univ ψ → ∃ Φ, scalarTest univ Φ ∧ perpTest Φ = ψ

def innerCut (η Φ : Plane → ℝ) (k : ℝ) (x : Plane) : ℝ :=
  η (k • x) * (Φ x - Φ 0)

def pointError (η Φ : Plane → ℝ) (k : ℝ) : Field := perpTest (innerCut η Φ k)

def innerBump (η : Plane → ℝ) : Prop :=
  scalarTest univ η ∧ (∀ x, ‖x‖ ≤ 1 → η x = 1) ∧ (∀ x, 2 ≤ ‖x‖ → η x = 0)

def smallScale (n : ℕ) : ℝ := (n:ℝ) + 1

def pointApprox (ψ : Field) (q : ℕ → Field) : Prop :=
  (∀ n, test away (q n)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ n, size univ 2 (jac (q n) - jac ψ) ≤ C ∧
    size univ 2 (q n - ψ) ≤ C / smallScale n ∧
    ∀ x, 2 / smallScale n < ‖x‖ → q n x = ψ x ∧ jac (q n) x = jac ψ x)

def PointTests : Prop := ∀ ψ, test univ ψ → ∃ q, pointApprox ψ q

end ExteriorFlow
