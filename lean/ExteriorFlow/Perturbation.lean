-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Stationary
public import ExteriorFlow.FluxDecomp
public import ExteriorFlow.TestForm
public import ExteriorFlow.LinearStokes

/-! # The perturbation equation as a linear equation with a concrete source -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}

theorem perturbation_pair {φ : Field} (hφ : test Ω φ) (hχ : Cutoff Ω χ)
    (α : ℝ) (hs : ∀ t ≥ 0, energySpace Ω (v t)) {t : ℝ} (ht : 0 ≤ t) :
    dotIntegral Ω (velocity χ α v t) φ =
      α * dotIntegral Ω (truncated χ t) φ + dotIntegral Ω (v t) φ := by
  have hi := background_test_integrable α hχ φ hφ t ht
  have hp : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hφ.2.1).mono_measure
      Measure.restrict_le_self
  have hj := integrable_field_inner (hs t ht).1 hp
  unfold dotIntegral velocity
  simp only [Pi.add_apply,inner_add_left,Pi.smul_apply]
  rw [integral_add hi hj]
  simp only [real_inner_smul_left,integral_const_mul]

theorem perturbation_rhs {φ : Field} (hφ : test Ω φ) (ho : IsOpen Ω)
    (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hl : Ladyzhenskaya Ω) (α : ℝ) {r : ℝ} (hr : 0 ≤ r) (hx : formSpace Ω (v r)) :
    dotIntegral Ω (quadratic (velocity χ α v r)) (jac φ) -
      dotIntegral Ω (grad Ω (velocity χ α v r)) (jac φ) +
      α * (dotIntegral Ω (jac (truncated χ r)) (jac φ) + dotIntegral Ω (remainder χ r) φ) =
    dotIntegral Ω (flux χ α v r) (jac φ) - dotIntegral Ω (grad Ω (v r)) (jac φ) +
      dotIntegral Ω (vortexForce χ α r) φ := by
  obtain ⟨hform,hgrad⟩ := test_formSpace ho hφ
  have hφ₂ := (compact_weakJac (Ω := Ω) hφ.1 hφ.2.1).1
  obtain ⟨_,_,hL⟩ := hl
  have hU := (ha.local_fourth r hr).1.const_smul α
  have hu := hU.add (hL _ hx).1
  have hi := (ha.gradient r hr).1.const_smul α
  have hv := (grad_of_exists hx.2.1).1
  have hq : dotIntegral Ω (quadratic (α • truncated χ r)) (jac φ) = 0 := by
    rw [angular_scale,form_smul_left, ← form_ae_right _ hgrad,(hb r hr).2 _ hform,mul_zero]
  have hz : dotIntegral Ω (vortexForce χ α r) φ = α * dotIntegral Ω (remainder χ r) φ := by
    simp only [vortexForce, dotIntegral, Pi.smul_apply, real_inner_smul_left,integral_const_mul]
  have huq : MemLp (quadratic (velocity χ α v r)) 2 (volume.restrict Ω) := mixed_mem hu hu
  have hbq : MemLp (quadratic (α • truncated χ r)) 2 (volume.restrict Ω) := mixed_mem hU hU
  have hG : grad Ω (velocity χ α v r) =ᵐ[volume.restrict Ω]
      α • jac (truncated χ r) + grad Ω (v r) := grad_velocity ho hχ ha α hr hx
  rw [form_ae_left hG,form_add_left hi hv hφ₂,form_smul_left,hz,
    nonlinear_flux_identity,form_sub_left huq hbq hφ₂,hq]
  ring

theorem linear_equation (ho : IsOpen Ω)
    (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hl : Ladyzhenskaya Ω) (hh : BackgroundHeat Ω χ)
    (hs : Solution Ω χ α v₀ v) :
    LinearEquation Ω v (flux χ α v) (vortexForce χ α) := by
  intro φ hφ s hs₀ t hst
  have ht := hs₀.trans hst
  obtain ⟨hu,hu'⟩ := hs.equation.2 φ hφ s hs₀ t ht hst
  obtain ⟨hg,hg'⟩ := hh φ hφ s hs₀ t hst
  let f := fun r => dotIntegral Ω (quadratic (velocity χ α v r)) (jac φ) -
    dotIntegral Ω (grad Ω (velocity χ α v r)) (jac φ)
  let g := fun r => dotIntegral Ω (jac (truncated χ r)) (jac φ) + dotIntegral Ω (remainder χ r) φ
  let rhs := fun r => dotIntegral Ω (flux χ α v r) (jac φ) -
    dotIntegral Ω (grad Ω (v r)) (jac φ) + dotIntegral Ω (vortexForce χ α r) φ
  have he : (fun r => f r + α * g r) =ᵐ[volume.restrict (uIoc s t)] rhs := by
    rw [uIoc_of_le hst]
    have hsub : volume.restrict (Ioc s t) ≤ volume.restrict (Ioi (0:ℝ)) :=
      Measure.restrict_mono (show Ioc s t ⊆ Ioi 0 from fun _ h => hs₀.trans_lt h.1) le_rfl
    filter_upwards [hs.noSlip.filter_mono (ae_mono hsub),ae_restrict_mem measurableSet_Ioc]
      with r hr hr'
    exact perturbation_rhs hφ ho hχ ha hb hl α (hs₀.trans hr'.1.le) hr.1
  have hi : IntervalIntegrable f volume s t := hu
  have hgi : IntervalIntegrable g volume s t := hg
  refine ⟨(hi.add (hgi.const_mul α)).congr_ae he,?_⟩
  have hsum : (∫ r in s..t, rhs r) = (∫ r in s..t, f r) + α * ∫ r in s..t, g r := by
    have hc : (∫ r in s..t, f r + α*g r) = ∫ r in s..t, rhs r :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp he)
    rw [← hc, intervalIntegral.integral_add hi (hgi.const_mul α),intervalIntegral.integral_const_mul]
  rw [perturbation_pair hφ hχ α hs.finite ht,perturbation_pair hφ hχ α hs.finite hs₀] at hu'
  change dotIntegral Ω (v t) φ - dotIntegral Ω (v s) φ = ∫ r in s..t, rhs r
  have h₁ : (α * dotIntegral Ω (truncated χ t) φ + dotIntegral Ω (v t) φ) -
      (α * dotIntegral Ω (truncated χ s) φ + dotIntegral Ω (v s) φ) = ∫ r in s..t, f r := hu'
  have h₂ : dotIntegral Ω (truncated χ t) φ - dotIntegral Ω (truncated χ s) φ =
      -(∫ r in s..t, g r) := hg'
  rw [hsum,← h₁,← neg_eq_iff_eq_neg.mpr h₂]
  ring

end ExteriorFlow
