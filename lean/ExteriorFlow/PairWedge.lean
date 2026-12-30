-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.ProjectionPair
public import ExteriorFlow.Bounds
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.FormTools

/-! # Two dimensional identity for transport in rotational form -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma transport_wedge_inner (u d : Plane) (A : Matrix2) :
    inner ℝ (tensor d u) A - inner ℝ (tensor u d) A =
    inner ℝ ((A (1,0) - A (0,1)) • u) (!₂[d 1, -d 0] : Plane) := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    tensor]
  ring

theorem transport_wedge {u d : Field} {J : Plane → Matrix2} {w : Plane → ℝ}
    (hu : MemLp u 4 volume) (hd : MemLp d 4 volume)
    (hj : MemLp J 2 volume)
    (he : ∀ᵐ x ∂volume, w x = J x (1,0) - J x (0,1)) :
    dotIntegral univ (fun x => tensor (d x) (u x)) J -
    dotIntegral univ (fun x => tensor (u x) (d x)) J =
    dotIntegral univ (fun x => w x • u x) (fun x => !₂[d x 1,-d x 0]) := by
  let : ENNReal.HolderTriple 4 4 2 := four_four
  have hdu : MemLp (fun x => tensor (d x) (u x)) 2
      (volume.restrict (univ : Region)) := by
    rw [Measure.restrict_univ]
    exact (tensor_estimate hd hu).1
  have hud : MemLp (fun x => tensor (u x) (d x)) 2
      (volume.restrict (univ : Region)) := by
    rw [Measure.restrict_univ]
    exact (tensor_estimate hu hd).1
  have hJ : MemLp J 2 (volume.restrict (univ : Region)) := by
    rw [Measure.restrict_univ]
    exact hj
  unfold dotIntegral
  rw [← integral_sub (integrable_field_inner hdu hJ)
    (integrable_field_inner hud hJ)]
  apply integral_congr_ae
  rw [Measure.restrict_univ]
  filter_upwards [he] with x hx
  simpa only [hx] using transport_wedge_inner (u x) (d x) (J x)

end ExteriorFlow
