-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes

/-! # An integrable forcing envelope with inverse square root decay -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem envelope_bound {Ω : Region} {v : PathField} {K : ℝ}
    (hK : 0 < K) (h : Bounded Ω v) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 1, Real.sqrt t * envelope (energy Ω v) (enstrophy Ω v) K t ≤ B := by
  obtain ⟨C, hC, hv, hg⟩ := h
  refine ⟨K * C * (Real.sqrt C + 1) + K, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have hn : Real.sqrt (energy Ω v t) ≤ C := by
    rw [energy, Real.sqrt_sq (size_nonneg Ω 2 (v t))]
    exact hv t ht0
  have hy : Real.sqrt t * Real.sqrt (enstrophy Ω v t) ≤ Real.sqrt C := by
    rw [← Real.sqrt_mul ht0]
    exact Real.sqrt_le_sqrt (hg t ht)
  have hwpos : 0 < weight t := by
    unfold weight
    positivity
  have hw : Real.sqrt t * (1 / weight t) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hwpos, one_mul]
    exact Real.sqrt_le_sqrt (by linarith : t ≤ 1 + t)
  have hs : Real.sqrt t ≤ 1 + t := by
    nlinarith [Real.sq_sqrt ht0, sq_nonneg (Real.sqrt t - 1)]
  have hlast : Real.sqrt t * (K / (1 + t)) ≤ K := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + t),
      mul_comm (Real.sqrt t) K]
    exact mul_le_mul_of_nonneg_left hs hK.le
  unfold envelope stress
  calc
    _ = K * Real.sqrt (energy Ω v t) *
        (Real.sqrt t * Real.sqrt (enstrophy Ω v t) +
          Real.sqrt t * (1 / weight t)) +
        Real.sqrt t * (K / (1 + t)) := by ring
    _ ≤ K * C * (Real.sqrt C + 1) + K := by
      refine add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left hn hK.le)
        (add_le_add hy hw) ?_ ?_) hlast
      · positivity
      · positivity

end ExteriorFlow
