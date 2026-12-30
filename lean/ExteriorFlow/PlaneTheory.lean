-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.PlaneResult
public import ExteriorFlow.PlaneVortex
public import ExteriorFlow.TransportPowers
public import ExteriorFlow.CurlEquation
public import ExteriorFlow.InitialKernel

/-! # Uniqueness from the linear heat kernel and the point-vortex theorem -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem oseen_power {p : ℝ} (hp : 2 < p) :
    LpPower (ENNReal.ofReal p) (1/p-1/2) oseen := by
  simpa [LpPower,size] using oseen_finite_power hp

theorem plane_transport {β : ℝ} {V : PathField} (hi : Interpolation univ)
    (hibp : PlaneByParts) (hh : GaussianOperators) (hv : PlaneSolution β V)
    (hw : WeakTrace V) :
    UniformL1 (totalCurl β V) ∧
      VorticityTransport (totalCurl β V) (planeVelocity β V) := by
  have h₄ : LpPower 4 (-(1:ℝ)/4) (β • oseen) := by
    convert (oseen_power (by norm_num : (2:ℝ) < 4)).scale β using 1 <;> norm_num
  have h₈ : LpPower 8 (-(3:ℝ)/8) (β • oseen) := by
    convert (oseen_power (by norm_num : (2:ℝ) < 8)).scale β using 1 <;> norm_num
  have hv₄ : LpPower 4 (-(1:ℝ)/4) V := by
    convert plane_velocity_power hi hv (by norm_num : (2:ℝ) ≤ 4) using 1 <;> norm_num
  have hv₈ : LpPower 8 (-(3:ℝ)/8) V := by
    convert plane_velocity_power hi hv (by norm_num : (2:ℝ) ≤ 8) using 1 <;> norm_num
  have hu := h₄.add hv₄ (by norm_num)
  have he := curl_heat hibp hv hu
  have ht := initial_convolution hh hv hw
  exact transport_endpoints (U := β • oseen) (V := V) hh he ht (plane_curl_power hv)
    (plane_energy_bounds hv).1 h₄ hu (h₈.add hv₈ (by norm_num))

/-- Proposition 4.1 for the plane solution class with weak solenoidal trace
zero. Assume interpolation, transport integration by parts, the Gaussian
operator and linear heat identities and estimates, density of rotated tests,
the Biot–Savart and mean value identities and point-vortex uniqueness. -/
theorem whole_plane (hi : Interpolation univ) (hibp : PlaneByParts) (hh : GaussianOperators)
    (hd : DenseStreams) (hhodge : HodgeTheory) (hggl : GallagherGallayLions) :
    PlaneUniqueness := by
  intro β V hv hw
  obtain ⟨hb,ht⟩ := plane_transport hi hibp hh hv hw
  have hm := mild_from_transport hhodge hv ht
  have htr := point_trace hv hw hm hb heat_trace rotated_tests
  exact vanishing_after_ggl hd hv (hggl β _ hm hb htr)

end ExteriorFlow
