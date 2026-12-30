-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Difference

/-! # The stationary angular background in the frozen energy test -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A t T : ℝ} {v : PathField}

private theorem quadratic_scale (u : Field) (α : ℝ) :
    quadratic (α • u) = α^2 • quadratic u := by
  funext x
  ext ij
  change (α * u x ij.1) * (α * u x ij.2) = α^2 * (u x ij.1 * u x ij.2)
  ring

theorem frozen_stress (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (hA : VortexEstimates Ω χ A)
    (hp : TransportByParts Ω) (hb : StationaryBackground Ω χ) (hl : Ladyzhenskaya Ω)
    (hT : 0 ≤ T) (hsol : solenoidal Ω (velocity χ α v t))
    (hd : formSpace Ω (frozen χ α v T t)) :
    fieldPair Ω (nsTensor Ω (velocity χ α v) t) (frozen χ α v T t) =
      -α * dotIntegral Ω (quadratic (frozen χ α v T t)) (jac (truncated χ T)) -
      α * dotIntegral Ω (jac (truncated χ T)) (grad Ω (frozen χ α v T t)) -
      enstrophy Ω (frozen χ α v T) t := by
  let u := velocity χ α v t
  let b := α • truncated χ T
  let d := frozen χ α v T t
  let J := jac (truncated χ T)
  obtain ⟨_,_,hL⟩ := hl
  have hd₄ : MemLp d 4 (volume.restrict Ω) := (hL d hd).1
  have hb₄ : MemLp b 4 (volume.restrict Ω) := (hA.local_fourth T hT).1.const_smul α
  have he : b + d = u := by dsimp [b,d,u,frozen]; abel
  have hu₄ : MemLp u 4 (volume.restrict Ω) := he ▸ (hb₄.add hd₄)
  have hj : MemLp J 2 (volume.restrict Ω) := (hA.gradient _ hT).1
  have hJ : weakJac Ω b (α • J) := weakJac_const_smul
    (smooth_weakJac (smooth_truncated hχ hT) hj) α
  have hD := (grad_of_exists hd.2.1).1
  have hG : grad Ω u =ᵐ[volume.restrict Ω] α • J + grad Ω d := by
    rw [← he]
    exact grad_velocity ho hχ hA α hT hd
  have hQ : MemLp (quadratic u) 2 (volume.restrict Ω) := mixed_mem hu₄ hu₄
  have hQb : MemLp (quadratic b) 2 (volume.restrict Ω) := mixed_mem hb₄ hb₄
  have hs : dotIntegral Ω (quadratic b) (grad Ω d) = 0 := by
    dsimp only [b]
    rw [quadratic_scale,form_smul_left,(hb T hT).2 _ hd,mul_zero]
  have hconv := convection_pair hp hsol hu₄ hb₄ hJ hd (show u-b = d from rfl)
  rw [form_sub_left hQ hQb hD,hs,sub_zero,form_smul_right] at hconv
  have ha := hJ.1.add hD
  have hh := (memLp_congr_ae hG).mpr ha
  change dotIntegral Ω (quadratic u - grad Ω u) (grad Ω d) =
    -α * dotIntegral Ω (quadratic d) J - α * dotIntegral Ω J (grad Ω d) -
      size Ω 2 (grad Ω d)^2
  rw [form_sub_left hQ hh hD, form_ae_left hG, form_add_left hJ.1 hD hD,
    form_self hD, form_smul_left, hconv]
  ring

end ExteriorFlow
