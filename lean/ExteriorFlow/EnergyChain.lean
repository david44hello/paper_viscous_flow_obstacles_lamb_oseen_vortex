-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Statements
public import ExteriorFlow.Uniform
public import ExteriorFlow.Frequency
public import ExteriorFlow.Spectral
public import ExteriorFlow.Frozen
public import ExteriorFlow.Smoothing

/-! # Energy estimates on an exterior solution -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- Frozen velocity ‖u(r) − αuχ(t)‖² and its dissipation for fixed final time t. -/
def frozen (χ : Plane → ℝ) (α : ℝ) (v : PathField) (t r : ℝ) : Field :=
  velocity χ α v r - α • truncated χ t

/-- The PDE estimates needed before applying the integrating factor.
These estimates are hypotheses of the reduction. -/
def FrozenTest (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v : PathField) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 0,
    let w := energy Ω (frozen χ α v t)
    let d := enstrophy Ω (frozen χ α v t)
    AbsolutelyContinuousOnInterval w 0 t ∧
    IntervalIntegrable d volume 0 t ∧
    (∀ s ∈ Icc 0 t, w s ≤ 2 * energy Ω v s +
      K * (Real.log (1+t) - Real.log (1+s))) ∧
    (∀ᵐ r ∂volume.restrict (Ioo 0 t), deriv w r + d r ≤ K / (1+t) * (w r + 1)) ∧
    (∀ᵐ r ∂volume.restrict (Ioo 0 t), enstrophy Ω v r ≤ 2 * d r + K / (1+r))

/-- Lemma 2.2 from the frozen-background test. -/
theorem two_time_of_frozen {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v : PathField}
    (hp : Profiles (energy Ω v) (enstrophy Ω v))
    (h : FrozenTest Ω χ α v) : TwoTime Ω v := by
  obtain ⟨K,hK,h⟩ := h
  apply frozen_estimate hp hK
  intro t ht
  obtain ⟨hw,hd,hws,hder,hy⟩ := h t ht
  refine ⟨energy Ω (frozen χ α v t), enstrophy Ω (frozen χ α v t), ?_,
    hw, hd, fun _ _ => sq_nonneg _, hws, hder, hy⟩
  simp [energy, frozen, velocity]

/-- Lemma 2.3 from Lemma 2.2 and the differential inequality in Proposition 2.1. -/
theorem smoothing_of_two_time {Ω : Region} {v a : PathField} {C : ℝ}
    (hr : RegularProfiles (energy Ω v) (enstrophy Ω v) (stokesSize Ω a))
    (hc : 0 < C) (hi : GradientInequality (energy Ω v) (enstrophy Ω v) (stokesSize Ω a) C)
    (he : TwoTime Ω v) : Smoothed Ω v a := by
  obtain ⟨B,hB,h⟩ := he
  exact smoothing_estimate hr hc hB hi h

/-- Spectral splitting at the level ρ²/(1+t). The projection estimates
are kept separate from the real-variable part of Proposition 3.1. -/
def ProjectionEstimates (Ω : Region) (v : PathField) (P : ℝ → Field → Field) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    let low := P (ρ^2 / (1+t)) (v t)
    let L := size Ω 2 low
    let H := size Ω 2 (v t - low)
    energy Ω v t = L^2 + H^2 ∧ H^2 ≤ (1+t) * enstrophy Ω v t / ρ^2 ∧
    L ≤ K + K * ρ *
      ((∫ r in (0:ℝ)..t, Real.sqrt (energy Ω v r) *
        (Real.sqrt (enstrophy Ω v r) + 1 / weight r)) / weight t)
      + K * ρ * Real.log (1+t) / weight t

theorem uniform_of_projection {Ω : Region} {v : PathField} {P : ℝ → Field → Field}
    (hp : Profiles (energy Ω v) (enstrophy Ω v))
    (he : TwoTime Ω v) (hP : ProjectionEstimates Ω v P) :
    UniformEnergy (energy Ω v) := by
  obtain ⟨K,hK,hs⟩ := hP
  obtain ⟨C,hC,he⟩ := he
  have hcs := fun t (ht : 0 ≤ t) => weighted_cauchy ht hp.nonneg hp.grad_nonneg
    (hp.continuous.mono Icc_subset_Ici_self) (hp.locally_integrable t ht)
  obtain ⟨B,hB,h⟩ := spectral_bound hp hK hcs (by
    intro t ht ρ hρ hρ'
    let low := P (ρ^2 / (1+t)) (v t)
    exact ⟨size Ω 2 low, size Ω 2 (v t - low), size_nonneg _ _ _, hs t ht ρ hρ hρ'⟩)
  exact uniform_energy_of_split hp hC he hB h

/-- Proposition 3.1 from the two-time, smoothing and projection estimates. -/
theorem bounded_of_projection {Ω : Region} {v a : PathField} {P : ℝ → Field → Field}
    (hp : Profiles (energy Ω v) (enstrophy Ω v))
    (he : TwoTime Ω v) (hs : Smoothed Ω v a)
    (hP : ProjectionEstimates Ω v P) : Bounded Ω v := by
  obtain ⟨N,hN,hv⟩ := uniform_of_projection hp he hP
  obtain ⟨K,hK,hsm⟩ := hs N hN
  refine ⟨max (Real.sqrt N) K, lt_max_of_lt_right hK, ?_, ?_⟩
  · intro t ht
    exact (Real.le_sqrt_of_sq_le (hv t ht)).trans (le_max_left _ _)
  · intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hz : 0 ≤ ∫ r in 3*t/4..t, stokesSize Ω a r :=
      intervalIntegral.integral_nonneg (by linarith) (fun r _ => sq_nonneg _)
    have hh := hsm t ht (fun s h => hv s (by linarith [h.1]))
    exact (le_add_of_nonneg_right (mul_nonneg ht0 hz)).trans
      (le_trans hh (le_max_right _ _))

end ExteriorFlow
