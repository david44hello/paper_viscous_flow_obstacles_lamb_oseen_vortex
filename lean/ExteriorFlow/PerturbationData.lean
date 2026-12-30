-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.StrongLinear
public import ExteriorFlow.BackgroundHeat
public import ExteriorFlow.Perturbation
public import ExteriorFlow.PlaneSolSum

/-! # Reconstruction of the full velocity equation from the perturbation problem -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- The formulation with compact spatial tests of the perturbation equation
and the regularity asserted for the energy solution by Gallay and Maekawa. -/
structure PerturbationData (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field)
    (v : PathField) : Prop where
  initial : v 0 =ᵐ[volume.restrict Ω] v₀
  finite : ∀ t ≥ 0, energySpace Ω (v t)
  continuous : ContinuousOn (fun t => inL2 Ω (v t)) (Ici 0)
  form : FormContinuous Ω v
  gradient : ∀ T > 0, MemLp (fun t => inL2 Ω (grad Ω (v t))) 2 (volume.restrict (Icc 0 T))
  evolution : LinearEquation Ω v (flux χ α v) (vortexForce χ α)

def PerturbationExistence (Ω : Region) (χ : Plane → ℝ) (α : ℝ) : Prop :=
  ∀ v₀, energySpace Ω v₀ → ∃ v, PerturbationData Ω χ α v₀ v

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}

theorem reconstruct_velocity (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hl : Ladyzhenskaya Ω) (h : PerturbationData Ω χ α v₀ v) :
    Solution Ω χ α v₀ v := by
  refine ⟨h.initial,h.finite,h.continuous,?_,h.gradient,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hx := h.form.1 r hr'
    have hs := smooth_truncated hχ hr'.le
    have hi : MemLp (jac (α • truncated χ r)) 2 (volume.restrict Ω) := by
      rw [jac_smul hs]
      exact (ha.gradient _ hr'.le).1.const_smul α
    exact ⟨hx,_,smooth_sum_weakJac (f := α • truncated χ r)
      hx.1.1 hx.2.1 (hs.const_smul α) hi⟩
  · intro t ht
    exact plane_solenoidal_sum (smooth_truncated hχ ht).continuous (hb _ ht).1 (h.finite _ ht) α
  · intro φ hφ s hs t ht hst
    have hs' : 0 ≤ s := hs
    have ht' : 0 ≤ t := ht
    let f := fun r => dotIntegral Ω (quadratic (velocity χ α v r)) (jac φ) -
      dotIntegral Ω (grad Ω (velocity χ α v r)) (jac φ)
    let g := fun r => dotIntegral Ω (jac (truncated χ r)) (jac φ) + dotIntegral Ω (remainder χ r) φ
    let p := fun r => dotIntegral Ω (flux χ α v r) (jac φ) - dotIntegral Ω (grad Ω (v r)) (jac φ) +
      dotIntegral Ω (vortexForce χ α r) φ
    obtain ⟨hi,he⟩ := h.evolution _ hφ s hs' t hst
    obtain ⟨hi',he'⟩ := background_heat hχ _ hφ s hs' t hst
    have hp : IntervalIntegrable p volume s t := hi
    have hg : IntervalIntegrable g volume s t := hi'
    have heq : (fun r => p r - α * g r) =ᵐ[volume.restrict (uIoc s t)] f := by
      rw [uIoc_of_le hst]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' := hs'.trans_lt hr.1
      exact sub_eq_of_eq_add (perturbation_rhs hφ ho hχ ha hb hl α hr'.le (h.form.1 _ hr')).symm
    refine ⟨(hp.sub (hg.const_mul α)).congr_ae heq,?_⟩
    have heqp : (∫ r in s..t, p r - α*g r) = ∫ r in s..t, f r :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp heq)
    change dotIntegral Ω (velocity χ α v t) φ - dotIntegral Ω (velocity χ α v s) φ =
      ∫ r in s..t, f r
    change dotIntegral Ω (v t) φ - dotIntegral Ω (v s) φ = ∫ r in s..t, p r at he
    change dotIntegral Ω (truncated χ t) φ - dotIntegral Ω (truncated χ s) φ =
      -(∫ r in s..t, g r) at he'
    rw [perturbation_pair hφ hχ α h.finite ht', perturbation_pair hφ hχ α h.finite hs',
      ← heqp, intervalIntegral.integral_sub hp (hg.const_mul α),intervalIntegral.integral_const_mul,
      ← he, ← neg_eq_iff_eq_neg.mpr he']
    ring

theorem perturbation_iff (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    (hb : StationaryBackground Ω χ) (hl : Ladyzhenskaya Ω) :
    PerturbationData Ω χ α v₀ v ↔ Solution Ω χ α v₀ v ∧ FormContinuous Ω v := by
  refine ⟨fun h => ⟨reconstruct_velocity ho hχ ha hb hl h,h.form⟩,?_⟩
  rintro ⟨h,hf⟩
  exact ⟨h.initial,h.finite,h.continuous,hf,h.gradient,
    linear_equation ho hχ ha hb hl (background_heat hχ) h⟩

theorem energy_existence_of_perturbation (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hl : Ladyzhenskaya Ω) (he : PerturbationExistence Ω χ α) : GMExistence Ω χ α := by
  intro f hf
  exact (he _ hf).imp (fun _ h => (perturbation_iff ho hχ ha hb hl).mp h)

end ExteriorFlow
