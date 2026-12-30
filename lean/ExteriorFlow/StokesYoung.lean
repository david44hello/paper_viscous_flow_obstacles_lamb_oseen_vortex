-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Absorption in the positive-time test -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem young_three (z a b c : ℝ) :
    z * (a + b + c) ≤ z^2 / 4 + 3 * (a^2 + b^2 + c^2) := by
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤ (z / 2 - (a + b + c))^2 +
        (a - b)^2 + (a - c)^2 + (b - c)^2 := by positivity
    _ = _ := by ring

private theorem background_squares (α A B t x y : ℝ) (ht : 0 ≤ t) :
    3 * ((|α| * (A / weight t) * y)^2 +
      (|α| * (A / (1+t)) * x)^2 + (|α| * (B / (1+t)))^2) =
    3 * α^2 * A^2 / (1+t) * y^2 +
      (3 * α^2 * A^2 * x^2 + 3 * α^2 * B^2) / (1+t)^2 := by
  have hw : (weight t)^2 = 1 + t := by
    unfold weight
    exact Real.sq_sqrt (by positivity)
  simp only [mul_pow, div_pow, sq_abs, hw]
  ring

theorem absorb_background {A B K : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x y z : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      K * Real.sqrt x * Real.sqrt z * z * y +
      |α| * (A / weight t * z * y + A / (1+t) * z * x + B / (1+t) * z) ≤
      C * Real.sqrt (Real.sqrt (x^2)) * Real.sqrt (y^2) *
        (Real.sqrt (z^2) * Real.sqrt (Real.sqrt (z^2))) +
      z^2 / 4 + C / (1+t) * y^2 + C * (1+x^2) / (1+t)^2 := by
  let C := K + 3 * α^2 * (A^2 + B^2)
  have hKC : K ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  have hsum : 3 * α^2 * (A^2 + B^2) ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_left hK.le
  have hAC : 3 * α^2 * A^2 ≤ C := by
    calc
      _ ≤ 3 * α^2 * (A^2 + B^2) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg B)) (by positivity)
      _ ≤ C := hsum
  have hBC : 3 * α^2 * B^2 ≤ C := by
    calc
      _ ≤ 3 * α^2 * (A^2 + B^2) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (sq_nonneg A)) (by positivity)
      _ ≤ C := hsum
  refine ⟨C, hK.trans_le hKC, ?_⟩
  intro t x y z ht hx hy hz
  simp only [Real.sqrt_sq hx, Real.sqrt_sq hy, Real.sqrt_sq hz]
  have hmain :
      K * Real.sqrt x * Real.sqrt z * z * y ≤
      C * Real.sqrt x * y * (z * Real.sqrt z) := by
    calc
      _ = K * (Real.sqrt x * y * (z * Real.sqrt z)) := by ring
      _ ≤ C * (Real.sqrt x * y * (z * Real.sqrt z)) :=
        mul_le_mul_of_nonneg_right hKC (by positivity)
      _ = _ := by ring
  have hyterm :
      3 * α^2 * A^2 / (1+t) * y^2 ≤ C / (1+t) * y^2 := by
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hAC (by positivity)) (sq_nonneg y)
  have hxterm :
      (3 * α^2 * A^2 * x^2 + 3 * α^2 * B^2) / (1+t)^2 ≤
      C * (1+x^2) / (1+t)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg (1+t))
    calc
      _ ≤ C * x^2 + C :=
        add_le_add (mul_le_mul_of_nonneg_right hAC (sq_nonneg x)) hBC
      _ = _ := by ring
  have hbg :
      |α| * (A / weight t * z * y + A / (1+t) * z * x + B / (1+t) * z) ≤
      z^2 / 4 + (C / (1+t) * y^2 + C * (1+x^2) / (1+t)^2) := by
    let a := |α| * (A / weight t) * y
    let b := |α| * (A / (1+t)) * x
    let c := |α| * (B / (1+t))
    calc
      _ = z * (a + b + c) := by
        dsimp [a, b, c]
        ring
      _ ≤ z^2 / 4 + 3 * (a^2 + b^2 + c^2) := young_three z a b c
      _ = z^2 / 4 + (3 * α^2 * A^2 / (1+t) * y^2 +
          (3 * α^2 * A^2 * x^2 + 3 * α^2 * B^2) / (1+t)^2) := by
        dsimp [a, b, c]
        rw [background_squares α A B t x y ht]
      _ ≤ _ := add_le_add (le_refl _) (add_le_add hyterm hxterm)
  simpa only [add_assoc] using add_le_add hmain hbg

end ExteriorFlow
