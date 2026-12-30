-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.MomentumLimit
public import ExteriorFlow.TensorPairing

/-! # The equation of the limit off the origin in both frames -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α β A : ℝ} {v₀ : Field} {v V : PathField}
    {T : ℕ → ℝ} {z : ℕ → Plane}

structure PlaneBounds (U : PathField) : Prop where
  div : ∀ t > 0, solenoidal univ (U t)
  fourth : ∀ t > 0, MemLp (U t) 4 volume
  gradient : ∀ t > 0, ∃ G, weakJac univ (U t) G
  stress : ∀ t > 0, MemLp (nsTensor univ U t) 2 (volume.restrict univ)
  uniform : ∀ s > 0, ∃ C : ℝ, 0 < C ∧ ∀ r ≥ s, size univ 2 (nsTensor univ U r) ≤ C

def balance (U : PathField) (ψ : Field) : Prop :=
  ∀ s > 0, ∀ t ≥ s, IntervalIntegrable (fun r =>
    dotIntegral univ (nsTensor univ U r) (jac ψ)) volume s t ∧
    dotIntegral univ (U t) ψ - dotIntegral univ (U s) ψ =
      ∫ r in s..t, dotIntegral univ (nsTensor univ U r) (jac ψ)

theorem PlaneBounds.tensor {U : PathField} (hu : PlaneBounds U) {r : ℝ} (hr : 0 < r)
    {ψ : Field} (hp : test univ ψ) :
    dotIntegral univ (nsTensor univ U r) (jac ψ) =
    dotIntegral univ (quadratic (U r)) (jac ψ) - dotIntegral univ (grad univ (U r)) (jac ψ) := by
  have h : MemLp (U r) 4 (volume.restrict univ) := by
    rw [Measure.restrict_univ]; exact hu.fourth r hr
  exact form_sub_left (mixed_mem h h) (grad_of_exists (hu.gradient _ hr)).1
    (compact_weakJac hp.1 hp.2.1).1

theorem punctured_equation (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hl : Ladyzhenskaya Ω) (hv : Solution Ω χ α v₀ v)
    (hreg : ∀ t > 0, formSpace Ω (v t)) (hT : Zoom T) (hz : Frame α z β)
    (hc : LocalLimit Ω v T z V) (hb : PlaneBounds (planeVelocity β V))
    {ψ : Field} (hp : test away ψ) : balance (planeVelocity β V) ψ := by
  let U := planeVelocity β V
  let u := fun k => rescaled Ω (velocity χ α v) (T k) (z k)
  have hp' := test_univ hp
  have hL (r : ℝ) (hr : 0 < r) : localL2 (U r) := local_of_four (hb.fourth _ hr)
  have hpair (r : ℝ) (hr : 0 < r) :
      Tendsto (fun k => dotIntegral univ (u k r) ψ) atTop (𝓝 (dotIntegral univ (U r) ψ)) :=
    local_test_convergence hp.1.continuous hp.2.1 (hL r hr)
      (fun _ hR => zoom_total_limit hχ hT hz hc hr hR)
  intro s hs t hst
  obtain ⟨B,hB⟩ := total_momentum_bound hχ hT hc α hp' hs hst
  apply weak_time_pass (C := B) (f := fun k r => momentum (u k r) ψ)
    hst _ hB _ (hpair s hs) (hpair t (hs.trans_le hst))
  · filter_upwards [lifted_admissible hχ hT hz hp] with k hk
    exact scaled_equation ho hχ ha hl hv hreg (zero_lt_one.trans_le (hT.2 k)) hp' hk hs hst
  · intro r hr
    have hr' := hs.trans_le hr.1
    have hI : localL2 (univ.indicator (U r)) := by simpa using hL r hr'
    rw [hb.tensor hr' hp',weak_lap_test isOpen_univ hI hp' (hb.gradient _ hr'), sub_neg_eq_add]
    exact total_momentum_limit hχ hT hz hc hp' hr' (hL r hr')

end ExteriorFlow
