-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.WeakTraceLimit

/-! # Rescaled fields, compactness and testing of an extracted limit -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

def rescaled (Ω : Region) (v : PathField) (T : ℝ) (z : Plane) (t : ℝ) (x : Plane) : Plane :=
  Real.sqrt T • Ω.indicator (v (T*t)) (Real.sqrt T • (x+z))

def mass (f : Field) (x : Plane) (R : ℝ) := size (Metric.ball x R) 2 f ^ 2
def fourth (Ω : Region) (v : PathField) (t : ℝ) := t ^ ((1:ℝ)/4) * size Ω 4 (v t)

/-- Application of the local interpolation inequality on the rescaled time-one slice. -/
def LocalInterpolation (Ω : Region) (v : PathField) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 1, ∀ B : ℝ, 0 < B →
    (∀ x, mass (rescaled Ω v T 0 1) x 1 ≤ B) → fourth Ω v T ^ 4 ≤ C * B

def Zoom (T : ℕ → ℝ) : Prop := Tendsto T atTop atTop ∧ ∀ k, 1 ≤ T k

/-- The two possible translations and their limiting circulations. -/
def Frame (α : ℝ) (z : ℕ → Plane) (β : ℝ) : Prop :=
  (z = 0 ∧ β = α) ∨ (Tendsto (fun k => ‖z k‖) atTop atTop ∧ β = 0)

/-- Convergence on positive-time cylinders with a global energy bound on the limit. -/
structure LocalLimit (Ω : Region) (v : PathField) (T : ℕ → ℝ)
    (z : ℕ → Plane) (V : PathField) : Prop where
  finite : ∀ t > 0, energySpace univ (V t)
  gradient : ∀ t > 0, ∃ G, weakJac univ (V t) G
  continuous : ContinuousOn (fun t => inL2 univ (V t)) (Ioi 0)
  bounded : ∃ K : ℝ, 0 < K ∧ ∀ t > 0, size univ 2 (V t) +
    Real.sqrt t * size univ 2 (grad univ (V t)) ≤ K
  strong : ∀ s > 0, ∀ t ≥ s, ∀ R > 0, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ r ∈ Icc s t,
      MemLp (rescaled Ω v (T k) (z k) r) 2 (volume.restrict (Metric.ball 0 R)) ∧
      size (Metric.ball 0 R) 2 (rescaled Ω v (T k) (z k) r - V r) < ε

def Compactness (Ω : Region) (v : PathField) : Prop :=
  ∀ T, Zoom T → ∀ z : ℕ → Plane,
    ∃ (σ : ℕ → ℕ) (V : PathField), StrictMono σ ∧ LocalLimit Ω v (T ∘ σ) (z ∘ σ) V

def away : Region := ({0} : Set Plane)ᶜ

/-- Each fixed test off the origin eventually misses the rescaled obstacles.
The fields φ k are the tests pulled back to the original exterior domain. -/
def TestApproximation (Ω : Region) (v : PathField) (T : ℕ → ℝ) (V : PathField) : Prop :=
  ∀ ψ, test away ψ → ∃ φ : ℕ → Field, (∀ᶠ k in atTop, formSpace Ω (φ k)) ∧
    Tendsto (fun k => size Ω 2 (φ k)) atTop (𝓝 (size univ 2 ψ)) ∧
    Tendsto (fun k => Real.sqrt (T k) * size Ω 2 (grad Ω (φ k))) atTop
      (𝓝 (size univ 2 (grad univ ψ))) ∧
    ∀ t > 0, Tendsto (fun k => dotIntegral Ω (v (T k * t)) (φ k)) atTop
      (𝓝 (dotIntegral univ (V t) ψ))

def LimitPassage (Ω : Region) (v : PathField) (α : ℝ) : Prop :=
  ∀ T, Zoom T → ∀ z β, Frame α z β → ∀ V, LocalLimit Ω v T z V →
    (∀ t > 0, ∃ G, weakJac univ (planeVelocity β V t) G) ∧
    weakNS univ (planeVelocity β V) (Ioi 0) ∧ TestApproximation Ω v T V

def DenseTests (D : Region) : Prop :=
  ∀ φ, energySpace univ φ → ∀ ε : ℝ, 0 < ε →
    ∃ ψ, test D ψ ∧ energySpace univ ψ ∧ size univ 2 (φ-ψ) < ε

theorem zoom_subseq {T : ℕ → ℝ} (h : Zoom T) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Zoom (T ∘ σ) :=
  ⟨h.1.comp hs.tendsto_atTop, fun k => h.2 (σ k)⟩

theorem frame_subseq {α β : ℝ} {z : ℕ → Plane} (h : Frame α z β)
    {σ : ℕ → ℕ} (hs : StrictMono σ) : Frame α (z ∘ σ) β := by
  rcases h with ⟨rfl,rfl⟩ | ⟨h,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  exact Or.inr ⟨h.comp hs.tendsto_atTop,rfl⟩

end ExteriorFlow
