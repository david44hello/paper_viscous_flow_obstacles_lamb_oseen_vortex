-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.BiotEquality
public import ExteriorFlow.CurlSize
public import ExteriorFlow.CurlTrace
public import ExteriorFlow.TraceL1
public import ExteriorFlow.CZero

/-! # From the weak velocity trace to a point vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {β : ℝ} {V : PathField}

def HeatTrace : Prop :=
  (∀ t > 0, Integrable (gaussian t) volume) ∧ ∀ φ, scalarTest univ φ →
    Tendsto (fun t => ∫ x, gaussian t x * φ x) (𝓝[>] 0) (𝓝 (φ 0))

def RotatedTests : Prop := ∀ φ, scalarTest univ φ → energySpace univ (perpTest φ)

/-- Distributional convergence of the vorticity against smooth tests. -/
theorem smooth_trace (hv : PlaneSolution β V) (hw : WeakTrace V)
    (hg : HeatTrace) (hp : RotatedTests)
    {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    Tendsto (fun t => ∫ x, totalCurl β V t x * φ x) (𝓝[>] 0) (𝓝 (β * φ 0)) := by
  have ht := ((hg.2 φ hφ).const_mul β).sub (hw _ (hp φ hφ))
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  change 0 < t at ht0
  obtain ⟨B,hB⟩ := scalarTest_abs_bound hφ
  have hgauss := (integrable_mul_of_abs_bound (hg.1 t ht0) hφ.1.continuous hB).const_mul β
  have hh : Integrable (fun x => curl (V t) x * φ x) volume :=
    (curl_size (hv.gradient _ ht0)).1.integrable_mul
    (hφ.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hφ.2.1)
  have he : (fun x => totalCurl β V t x * φ x) = (fun x =>
      β * (gaussian t x * φ x) + curl (V t) x * φ x) := by
    funext x
    unfold totalCurl
    ring
  rw [he,integral_add hgauss hh,integral_const_mul,
    curl_pairing (hv.finite t ht0) (hv.gradient t ht0) hφ,sub_eq_add_neg]

theorem point_trace (hv : PlaneSolution β V) (hw : WeakTrace V)
    (hm : MildVorticity (totalCurl β V)) (hb : UniformL1 (totalCurl β V))
    (hg : HeatTrace) (hp : RotatedTests) : PointTrace β (totalCurl β V) := by
  obtain ⟨C,hC,hb⟩ := hb
  intro φ hc hf
  exact extend_trace hC (fun t ht => memLp_one_iff_integrable.mp (hm.finite t ht).1) hb
    (fun _ h => smooth_trace hv hw hg hp h) φ hc (dense_scalar_tests hc hf)

end ExteriorFlow
