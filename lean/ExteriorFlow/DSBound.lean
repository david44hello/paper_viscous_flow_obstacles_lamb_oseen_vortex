-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Optimization of the Dan–Shibata semigroup estimate -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem optimize_heat {p q N K : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ s > 0, N ≤ K * (p / Real.sqrt s + Real.sqrt s * q)) :
    N ≤ 2*K*Real.sqrt p*Real.sqrt q := by
  have hp' : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hq' : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h₁ : p / (Real.sqrt p / Real.sqrt q) =
      Real.sqrt p * Real.sqrt q := by
    rw [div_div_eq_mul_div, div_eq_iff hp'.ne']
    calc
      p * Real.sqrt q = (Real.sqrt p)^2 * Real.sqrt q := by
        rw [Real.sq_sqrt hp.le]
      _ = Real.sqrt p * Real.sqrt q * Real.sqrt p := by ring
  have h₂ : Real.sqrt p / Real.sqrt q * q =
      Real.sqrt p * Real.sqrt q := by
    rw [div_mul_eq_mul_div, div_eq_iff hq'.ne']
    calc
      Real.sqrt p * q = Real.sqrt p * (Real.sqrt q)^2 := by
        rw [Real.sq_sqrt hq.le]
      _ = Real.sqrt p * Real.sqrt q * Real.sqrt q := by ring
  calc
    N ≤ K * (p / Real.sqrt (p / q) + Real.sqrt (p / q) * q) :=
      h (p / q) (div_pos hp hq)
    _ = 2*K*Real.sqrt p*Real.sqrt q := by
      rw [Real.sqrt_div hp.le, h₁, h₂]
      ring

private lemma young_cubic (a b : ℝ) (ha : 0 ≤ a) :
    a * (b^2 * b) ≤ b^4 / 4 + 16 * a^4 := by
  nlinarith only [sq_nonneg (b^2 - 4 * a * b),
    sq_nonneg (b^2 - 8 * a^2), pow_nonneg ha 4]

private lemma sqrt_fourth {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)^4 = x^2 := by
  calc
    (Real.sqrt x)^4 = ((Real.sqrt x)^2)^2 := by ring
    _ = x^2 := by rw [Real.sq_sqrt hx]

theorem young_convection {B n y z : ℝ}
    (hb : 0 ≤ B) (hn : 0 ≤ n) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    B * Real.sqrt (Real.sqrt n) * Real.sqrt y * (Real.sqrt z * Real.sqrt (Real.sqrt z)) ≤
      z / 4 + 16 * B^4 * n * y^2 := by
  have ha : 0 ≤ B * Real.sqrt (Real.sqrt n) * Real.sqrt y :=
    mul_nonneg (mul_nonneg hb (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h := young_cubic (B * Real.sqrt (Real.sqrt n) * Real.sqrt y)
    (Real.sqrt (Real.sqrt z)) ha
  rw [Real.sq_sqrt (Real.sqrt_nonneg z),
    sqrt_fourth (Real.sqrt_nonneg z), Real.sq_sqrt hz,
    mul_pow, mul_pow, sqrt_fourth (Real.sqrt_nonneg n),
    Real.sq_sqrt hn, sqrt_fourth hy] at h
  simpa only [mul_assoc] using h

end ExteriorFlow
