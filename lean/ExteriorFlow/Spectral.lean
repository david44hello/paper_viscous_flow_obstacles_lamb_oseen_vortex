-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Bounds

/-! # High and low spectral pieces yield the split inequality -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem spectral_bound {n y : ℝ → ℝ} {K : ℝ}
    (_hr : Profiles n y) (hk : 0 < K)
    (hcs : ∀ t ≥ 0,
      ((∫ r in (0 : ℝ)..t, Real.sqrt (n r) * (Real.sqrt (y r) + 1 / weight r)) / weight t) ^ 2
        ≤ 4 * past n t * (1 + diss y t))
    (hs : ∀ t > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∃ L H : ℝ, 0 ≤ L ∧ n t = L^2 + H^2 ∧ H^2 ≤ (1+t) * y t / ρ^2 ∧
        L ≤ K + K * ρ *
          ((∫ r in (0 : ℝ)..t, Real.sqrt (n r) * (Real.sqrt (y r) + 1 / weight r)) / weight t)
            + K * ρ * Real.log (1+t) / weight t) :
    ∃ B : ℝ, 0 < B ∧ SplitBound n y B := by
  refine ⟨18 * K^2, by positivity, ?_⟩
  intro t ht ρ hρ hρ1
  obtain ⟨L, H, hL0, hn, hH, hL⟩ := hs t ht ρ hρ hρ1
  let i : ℝ :=
    (∫ r in (0 : ℝ)..t, Real.sqrt (n r) * (Real.sqrt (y r) + 1 / weight r)) / weight t
  have hi : i ^ 2 ≤ 4 * past n t * (1 + diss y t) := hcs t ht.le
  have hw : 0 < weight t := by
    unfold weight
    positivity
  have hw2 : weight t * weight t = 1 + t := by
    rw [← sq]
    exact Real.sq_sqrt (show 0 ≤ 1 + t by linarith)
  have hlog : Real.log (1 + t) ≤ 2 * weight t := by
    calc
      Real.log (1 + t) = Real.log (weight t * weight t) :=
        congrArg Real.log hw2.symm
      _ ≤ 2 * weight t := by
        rw [Real.log_mul hw.ne' hw.ne']
        linarith only [Real.log_le_sub_one_of_pos hw]
  have hterm : K * ρ * Real.log (1 + t) / weight t ≤ 2 * K := by
    apply (div_le_iff₀ hw).2
    calc
      K * ρ * Real.log (1 + t) ≤ K * ρ * (2 * weight t) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ K * 1 * (2 * weight t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ1 hk.le) (by positivity)
      _ = 2 * K * weight t := by ring
  have hlow : L ≤ 3 * K + K * ρ * i := by
    change L ≤ K + K * ρ * i + K * ρ * Real.log (1 + t) / weight t at hL
    linarith only [hL, hterm]
  have hi' : i ^ 2 ≤ 9 * (past n t * (1 + diss y t)) := by
    nlinarith only [hi, sq_nonneg i]
  have hlow_sq :
      L ^ 2 ≤ 18 * K ^ 2 + 18 * K ^ 2 * ρ ^ 2 * past n t * (1 + diss y t) := by
    calc
      L ^ 2 ≤ (3 * K + K * ρ * i) ^ 2 :=
        pow_le_pow_left₀ hL0 hlow 2
      _ ≤ 18 * K ^ 2 + 2 * K ^ 2 * ρ ^ 2 * i ^ 2 := by
        nlinarith only [sq_nonneg (3 * K - K * ρ * i)]
      _ ≤ 18 * K ^ 2 + 2 * K ^ 2 * ρ ^ 2 *
          (9 * (past n t * (1 + diss y t))) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hi' (by positivity)) _
      _ = 18 * K ^ 2 + 18 * K ^ 2 * ρ ^ 2 * past n t * (1 + diss y t) := by
        ring
  calc
    n t = L ^ 2 + H ^ 2 := hn
    _ ≤ (18 * K ^ 2 + 18 * K ^ 2 * ρ ^ 2 * past n t * (1 + diss y t)) +
        (1 + t) * y t / ρ ^ 2 := add_le_add hlow_sq hH
    _ = (1 + t) * y t / ρ ^ 2 + 18 * K ^ 2 +
        18 * K ^ 2 * ρ ^ 2 * past n t * (1 + diss y t) := by ring

end ExteriorFlow
