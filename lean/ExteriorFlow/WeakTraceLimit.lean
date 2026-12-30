-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Trace

/-! # Pass the scaled low frequency estimate to weak limits -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem trace_by_approximation {V : PathField} {D : Set Field}
    (hd : ∀ φ, energySpace univ φ → ∀ ε : ℝ, 0 < ε →
      ∃ ψ ∈ D, energySpace univ ψ ∧ size univ 2 (φ-ψ) < ε)
    (_hv : ∀ t > 0, energySpace univ (V t))
    {C : ℝ} (hc : 0 < C) (hb : ∀ t > 0, size univ 2 (V t) ≤ C)
    (hp : ∀ t > 0, ∀ φ ψ, energySpace univ φ → energySpace univ ψ →
      |dotIntegral univ (V t) φ - dotIntegral univ (V t) ψ| ≤
        size univ 2 (V t) * size univ 2 (φ-ψ))
    (h : ∀ ψ ∈ D, ∃ K : ℝ, ∀ t > 0, |dotIntegral univ (V t) ψ| ≤ K * Real.sqrt t) :
    WeakTrace V := by
  intro φ hφ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hψD, hψ, herr⟩ :=
    hd φ hφ (ε / (2 * C)) (by positivity)
  obtain ⟨K, hK⟩ := h ψ hψD
  have herr' : C * size univ 2 (φ - ψ) < ε / 2 := by
    calc
      C * size univ 2 (φ - ψ) < C * (ε / (2 * C)) :=
        mul_lt_mul_of_pos_left herr hc
      _ = ε / 2 := by field_simp
  have hs : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
  have hs' : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hs.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => K * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hs'.const_mul K
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * Real.sqrt t < ε / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht hkt
  have ht' : 0 < t := ht
  have hdiff :
      |dotIntegral univ (V t) φ - dotIntegral univ (V t) ψ| < ε / 2 := by
    calc
      |dotIntegral univ (V t) φ - dotIntegral univ (V t) ψ| ≤
          size univ 2 (V t) * size univ 2 (φ - ψ) :=
        hp t ht' φ ψ hφ hψ
      _ ≤ C * size univ 2 (φ - ψ) :=
        mul_le_mul_of_nonneg_right (hb t ht') (size_nonneg univ 2 (φ - ψ))
      _ < ε / 2 := herr'
  have htest : |dotIntegral univ (V t) ψ| < ε / 2 :=
    lt_of_le_of_lt (hK t ht') hkt
  calc
    dist (dotIntegral univ (V t) φ) 0 ≤
        dist (dotIntegral univ (V t) φ) (dotIntegral univ (V t) ψ) +
          dist (dotIntegral univ (V t) ψ) 0 :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [Real.dist_eq, Real.dist_eq, sub_zero]
      exact add_lt_add hdiff htest
    _ = ε := by ring

end ExteriorFlow
