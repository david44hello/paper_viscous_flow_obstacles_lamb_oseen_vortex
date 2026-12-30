-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.ProjectionPair
public import ExteriorFlow.SmoothVortex

/-! # Integrability of spatial test pairings with the full velocity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem background_test_integrable {Ω : Region} {χ : Plane → ℝ} (α : ℝ)
    (hχ : Cutoff Ω χ) (φ : Field) (hφ : test Ω φ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun x => inner ℝ (α • truncated χ t x) (φ x)) (volume.restrict Ω) := by
  have hθ : Continuous (theta t) :=
    (smooth_oseen (1 + t) (by linarith)).continuous
  have htr : Continuous (truncated χ t) :=
    hχ.smooth.continuous.smul hθ
  have hα : Continuous (fun _ : Plane => α) := continuous_const
  have hb : Continuous (fun x => α • truncated χ t x) := hα.smul htr
  let f : Plane → ℝ := fun x => inner ℝ (α • truncated χ t x) (φ x)
  have hf : Continuous f := hb.inner hφ.1.continuous
  have hsub : Function.support f ⊆ Function.support φ := by
    intro x hx
    change f x ≠ 0 at hx
    change φ x ≠ 0
    intro hxφ
    exact hx (by simp [f, hxφ])
  have hfc : HasCompactSupport f := by
    have hK : IsCompact (closure (Function.support φ)) := hφ.2.1
    change IsCompact (closure (Function.support f))
    exact hK.of_isClosed_subset isClosed_closure (closure_mono hsub)
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  exact hi.restrict

theorem velocity_test_integrable {Ω : Region} {χ : Plane → ℝ} {α : ℝ}
    {v : PathField} (hχ : Cutoff Ω χ) (hv : ∀ t ≥ 0, energySpace Ω (v t))
    (φ : Field) (hφ : test Ω φ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun x => inner ℝ (velocity χ α v t x) (φ x)) (volume.restrict Ω) := by
  have hφL : MemLp φ 2 (volume : Measure Plane) := by
    have hc : Continuous φ := hφ.1.continuous
    have hs : HasCompactSupport φ := hφ.2.1
    apply Continuous.memLp_of_hasCompactSupport <;> assumption
  have hφΩ : MemLp φ 2 (volume.restrict Ω) :=
    hφL.mono_measure Measure.restrict_le_self
  have hpert := integrable_field_inner (hv t ht).1 hφΩ
  have hback := background_test_integrable α hχ φ hφ t ht
  simp only [velocity, Pi.add_apply, Pi.smul_apply, inner_add_left]
  exact hback.add hpert

end ExteriorFlow
