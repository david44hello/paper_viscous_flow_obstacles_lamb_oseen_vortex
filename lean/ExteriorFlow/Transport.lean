-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Hodge
public import ExteriorFlow.CurlRigidity

/-! # From physical vorticity transport to whole-plane uniqueness -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

def transportFlux (h : ℝ) (ω : Plane → ℝ) (u : Field) (x : Plane) : ℝ :=
  ∫ y, inner ℝ ((-gaussian h (x-y) / (2*h)) • (x-y)) (ω y • u y)

/-- Vorticity transported by the given physical velocity. This assumption
contains no recovery of the velocity by solving an elliptic problem. -/
structure VorticityTransport (W : Vorticity) (U : PathField) : Prop where
  finite : ∀ t > 0, MemLp (W t) 1 volume ∧ MemLp (W t) ⊤ volume
  cont_one : ContinuousOn (fun t => inLpReal 1 (W t)) (Ioi 0)
  cont_top : ContinuousOn (fun t => inLpReal ⊤ (W t)) (Ioi 0)
  heat : ∀ s > 0, ∀ t > s, ∀ᵐ x ∂volume,
    Integrable (fun y => gaussian (t-s) (x-y) * W s y) volume ∧
    IntervalIntegrable (fun r => transportFlux (t-r) (W r) (U r) x) volume s t ∧
    W t x = heatAction (t-s) (W s) x - ∫ r in s..t, transportFlux (t-r) (W r) (U r) x

theorem mild_from_transport (hh : HodgeTheory) {β : ℝ} {V : PathField}
    (hv : PlaneSolution β V)
    (h : VorticityTransport (totalCurl β V) (planeVelocity β V)) :
    MildVorticity (totalCurl β V) := by
  refine ⟨h.finite,h.cont_one,h.cont_top,fun t ht => biot_kernel_integrable
    (memLp_one_iff_integrable.mp (h.finite t ht).1),?_⟩
  intro s hs t ht
  filter_upwards [h.heat s hs t ht] with x hx
  have he : EqOn (fun r => transportFlux (t-r) (totalCurl β V r) (planeVelocity β V r) x)
      (fun r => heatFlux (t-r) (totalCurl β V r) x) (uIcc s t) := by
    rw [uIcc_of_le ht.le]
    intro r hr
    have hpos := hs.trans_le hr.1
    have hid := velocity_is_biot hh hv hpos (h.finite r hpos).1 (h.finite r hpos).2
    apply integral_congr_ae
    filter_upwards [hid] with y hy
    rw [hy]
  exact ⟨hx.1, hx.2.1.congr (he.mono uIoc_subset_uIcc),
    hx.2.2.trans (by rw [intervalIntegral.integral_congr he])⟩

end ExteriorFlow
