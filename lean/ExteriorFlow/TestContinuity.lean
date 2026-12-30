-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.ProjectionPair

/-! # Testing weak convergence on a strongly varying orbit -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem weak_moving_test {V : PathField} (h : WeakTrace V)
    (hf : ∀ r > 0, energySpace univ (V r))
    {K : ℝ} (_hk : 0 < K) (hb : ∀ r > 0, size univ 2 (V r) ≤ K)
    {p : ℝ → Field} {ψ : Field} (hp : energySpace univ ψ)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), energySpace univ (p r))
    (hc : Tendsto (fun r => size univ 2 (p r - ψ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => dotIntegral univ (V r) (p r)) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r :=
    self_mem_nhdsWithin
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |dotIntegral univ (V r) (p r) - dotIntegral univ (V r) ψ| ≤
        K * size univ 2 (p r - ψ) := by
    filter_upwards [hpos, he] with r hr her
    exact (pairing_difference (hf r hr) her hp).trans
      (mul_le_mul_of_nonneg_right (hb r hr) (size_nonneg univ 2 (p r - ψ)))
  have hsmall : Tendsto (fun r => K * size univ 2 (p r - ψ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul K
  have hneg : Tendsto (fun r => -(K * size univ 2 (p r - ψ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using hsmall.neg
  have hdiff : Tendsto
      (fun r => dotIntegral univ (V r) (p r) - dotIntegral univ (V r) ψ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hsmall ?_ ?_
    · exact hbound.mono fun _ hr => (abs_le.mp hr).1
    · exact hbound.mono fun _ hr => (abs_le.mp hr).2
  simpa only [sub_add_cancel, zero_add] using hdiff.add (h ψ hp)

end ExteriorFlow
