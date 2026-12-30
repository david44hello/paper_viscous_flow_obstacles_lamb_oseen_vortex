-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits

/-! # Pass to the limit in the time-rescaled low-frequency pairing -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem scaled_test_limit {Ω : Region} {v : PathField} {v₀ : Field}
    {S : ℝ → Field → Field} {T : ℕ → ℝ} {V : PathField}
    (hT : Zoom T) (ha : TestApproximation Ω v T V)
    (hl : LowFrequency Ω v₀ v S)
    (hd : Tendsto (fun t => size Ω 2 (S t v₀)) atTop (𝓝 0)) :
    ∀ ψ, test away ψ → ∃ K : ℝ, ∀ t > 0, |dotIntegral univ (V t) ψ| ≤ K * Real.sqrt t := by
  obtain ⟨C, _, hbound⟩ := hl
  intro ψ hψ
  obtain ⟨φ, hφ, hsize, hgrad, hpair⟩ := ha ψ hψ
  refine ⟨C * size univ 2 (grad univ ψ), ?_⟩
  intro t ht
  have htime : Tendsto (fun k => T k * t) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [hT.1.eventually (eventually_ge_atTop (b / t))] with k hk
    exact (div_le_iff₀ ht).mp hk
  have hdecay : Tendsto (fun k => size Ω 2 (S (T k * t) v₀)) atTop (𝓝 0) :=
    hd.comp htime
  calc
    |dotIntegral univ (V t) ψ| ≤
        C * Real.sqrt t * size univ 2 (grad univ ψ) := by
      refine limiting_pairing (c := C * Real.sqrt t)
        (d := fun k => size Ω 2 (φ k))
        (hpair t ht) hdecay ⟨_, hsize⟩ hgrad ?_
      filter_upwards [htime.eventually (eventually_ge_atTop (1 : ℝ)),hφ] with k hk hφk
      have hTk : 0 ≤ T k := le_trans zero_le_one (hT.2 k)
      refine (hbound (T k * t) hk (φ k) hφk).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hTk]
      ring
    _ = C * size univ 2 (grad univ ψ) * Real.sqrt t := by ring

end ExteriorFlow
