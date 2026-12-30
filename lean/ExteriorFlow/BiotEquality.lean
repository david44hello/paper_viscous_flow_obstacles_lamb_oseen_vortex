-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane

/-! # Velocity identification from the Gaussian vorticity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem biot_congr {u v : Plane → ℝ} (h : u =ᵐ[volume] v) :
    biot u = biot v := by
  funext x
  unfold biot
  apply integral_congr_ae
  filter_upwards [h] with y hy
  exact congrArg (fun c : ℝ => c • biotKernel (x - y)) hy

theorem cancel_biot {β : ℝ} {V : PathField} {t : ℝ}
    (hU : planeVelocity β V t =ᵐ[volume] biot (totalCurl β V t))
    (hg : biot (fun x => β * gaussian t x) =ᵐ[volume] β • oseen t)
    (he : totalCurl β V t =ᵐ[volume] (fun x => β * gaussian t x)) :
    V t =ᵐ[volume] 0 := by
  rw [biot_congr he] at hU
  have h := hU.trans hg
  unfold planeVelocity at h
  filter_upwards [h] with x hx
  change (β • oseen t) x + V t x = (β • oseen t) x at hx
  change V t x = (0 : Plane)
  exact add_left_cancel (hx.trans (add_zero _).symm)

end ExteriorFlow
