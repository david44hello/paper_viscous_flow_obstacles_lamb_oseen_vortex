-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.FormTools
public import ExteriorFlow.TensorPairing
public import ExteriorFlow.FrozenLaw

/-! # Cancellation of transport in the difference-energy identity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {u v d : Field} {χ : Plane → ℝ} {A α : ℝ}

theorem transport_cancel (hp : TransportByParts Ω)
    (hd : formSpace Ω d) (hd' : MemLp d 4 (volume.restrict Ω))
    (hu : solenoidal Ω u) (hu' : MemLp u 4 (volume.restrict Ω)) :
    dotIntegral Ω (mixed d u) (grad Ω d) = 0 := by
  have h := hp d u d _ hd hd' hu hu' hd' (grad_of_exists hd.2.1)
  linarith

/-- This identity applies to the full velocity difference and to the
difference with a background held fixed in time. -/
theorem convection_pair (hp : TransportByParts Ω)
    (hu : solenoidal Ω u) (hu' : MemLp u 4 (volume.restrict Ω))
    (hv' : MemLp v 4 (volume.restrict Ω)) {J : Plane → Matrix2} (hv : weakJac Ω v J)
    (hd : formSpace Ω d) (he : u-v = d) :
    dotIntegral Ω (quadratic u - quadratic v) (grad Ω d) =
      -dotIntegral Ω (quadratic d) J := by
  have hd' : MemLp d 4 (volume.restrict Ω) := he ▸ (hu'.sub hv')
  rw [quadratic_difference_pair hu' hv' (grad_of_exists hd.2.1).1, he,
      transport_cancel hp hd hd' hu hu',zero_add]
  exact hp d d v J hd hd' hd.1.2 hd' hv' hv

theorem difference_stress (hp : TransportByParts Ω)
    (hu : solenoidal Ω u) (hu' : MemLp u 4 (volume.restrict Ω))
    (hv' : MemLp v 4 (volume.restrict Ω)) {J : Plane → Matrix2} (hv : weakJac Ω v J)
    (hd : formSpace Ω d) (he : u-v = d)
    (huG : grad Ω u =ᵐ[volume.restrict Ω] grad Ω d + J)
    (hvG : grad Ω v =ᵐ[volume.restrict Ω] J) :
    fieldPair Ω (quadratic u - grad Ω u - (quadratic v - grad Ω v)) d =
      -dotIntegral Ω (quadratic d) J - size Ω 2 (grad Ω d)^2 := by
  have hg := (grad_of_exists hd.2.1).1
  have hF : quadratic u - grad Ω u - (quadratic v - grad Ω v) =ᵐ[volume.restrict Ω]
      (quadratic u - quadratic v) - grad Ω d := by
    filter_upwards [huG,hvG] with x h₁ h₂
    simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ ⊢
    rw [h₁,h₂]
    abel
  have hq := (mixed_mem hu' hu').sub (mixed_mem hv' hv')
  change MemLp (quadratic u - quadratic v) 2 (volume.restrict Ω) at hq
  unfold fieldPair
  rw [form_ae_left hF,form_sub_left hq hg hg,form_self hg,convection_pair hp hu hu' hv' hv hd he]

theorem transport_bound {t : ℝ} (ht : 0 ≤ t) (ha : VortexEstimates Ω χ A)
    (hd : formSpace Ω d) (hd' : MemLp d 4 (volume.restrict Ω))
    (hv : formSpace Ω v) (α : ℝ) :
    -dotIntegral Ω (quadratic d) (α • jac (truncated χ t) + grad Ω v) ≤
      size Ω 4 d ^ 2 * size Ω 2 (grad Ω v) + (|α| * A) / (1+t) * size Ω 2 d ^ 2 := by
  have hq : MemLp (quadratic d) 2 (volume.restrict Ω) := mixed_mem hd' hd'
  have hvG := (grad_of_exists hv.2.1).1
  have he : dotIntegral Ω (quadratic d) (α • jac (truncated χ t) + grad Ω v) =
      α * dotIntegral Ω (quadratic d) (jac (truncated χ t)) +
      dotIntegral Ω (quadratic d) (grad Ω v) := by
    have hi := ((ha.gradient t ht).1.const_smul α)
    rw [← form_smul_right]
    unfold dotIntegral
    simp only [Pi.add_apply,inner_add_right]
    exact integral_add (integrable_field_inner hq hi) (integrable_field_inner hq hvG)
  rw [he,neg_add,add_comm]
  apply add_le_add
  · exact (neg_le_abs _).trans ((pairing_bound hq hvG).trans
      (mul_le_mul_of_nonneg_right (quadratic_norm hd') (size_nonneg _ _ _)))
  · apply (neg_le_abs _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (frozen_convection ht ha hd.1.1) (abs_nonneg α)).trans_eq
      (by ring)

end ExteriorFlow
