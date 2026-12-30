-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.ForceNorm
public import ExteriorFlow.FourPair

/-! # Bounds in the dual of the intersection of the second and fourth power spaces -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem first_force {Ω : Region} {χ : Plane → ℝ} {r A B M : ℝ} {v : PathField}
    (ha : VortexEstimates Ω χ A) (hr : 0 < r)
    (hR : energySpace Ω (remainder χ r) ∧ size Ω 2 (remainder χ r) ≤ B / (1+r))
    (hB : 0 < B) (_hM : 0 < M)
    (hx : formSpace Ω (v r)) (hv₄ : MemLp (v r) 4 (volume.restrict Ω))
    (h₄ : size Ω 4 (v r) ≤ M) (h₂ : size Ω 2 (grad Ω (v r)) ≤ M)
    (α : ℝ) {φ : Field} (hφ : test Ω φ) :
    |-advectionTest Ω φ (v r) (grad Ω (v r)) +
        α * (-advectionTest Ω φ (truncated χ r) (grad Ω (v r)) -
          advectionTest Ω φ (v r) (jac (truncated χ r)) + dotIntegral Ω (remainder χ r) φ)| ≤
      (M*M + |α| * (A*M + M*Real.sqrt A + B)) * (size Ω 4 φ + size Ω 2 φ) := by
  have hA := ha.positive
  have hJ := (grad_of_exists hx.2.1).1
  have hm : MemLp φ 4 (volume.restrict Ω) := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hm' : MemLp φ 2 (volume.restrict Ω) := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  obtain ⟨hu,hu'⟩ := ha.local_fourth r hr.le
  obtain ⟨hg,hg'⟩ := ha.gradient r hr.le
  have ha' : 1 ≤ 1+r := le_add_of_nonneg_right hr.le
  have hgrad := Real.le_sqrt_of_sq_le (hg'.trans (div_le_self hA.le ha'))
  let L := size Ω 4 φ + size Ω 2 φ
  have hL : 0 ≤ L := add_nonneg (size_nonneg _ _ _) (size_nonneg _ _ _)
  have hL₄ : size Ω 4 φ ≤ L := le_add_of_nonneg_right (size_nonneg _ _ _)
  have hL₂ : size Ω 2 φ ≤ L := le_add_of_nonneg_left (size_nonneg _ _ _)
  have est {f : Field} {J : Plane → Matrix2} {m n : ℝ}
      (hf : MemLp f 4 (volume.restrict Ω)) (hj : MemLp J 2 (volume.restrict Ω))
      (hf' : size Ω 4 f ≤ m) (hj' : size Ω 2 J ≤ n) :
      |advectionTest Ω φ f J| ≤ L*m*n :=
    (advection_four hm hf hj).trans
      (mul_le_mul (mul_le_mul hL₄ hf' (size_nonneg _ _ _) hL) hj' (size_nonneg _ _ _)
        (mul_nonneg hL ((size_nonneg _ _ _).trans hf')))
  have h₁ := est hv₄ hJ h₄ h₂
  have h₂' := est hu hJ hu' h₂
  have h₃ := est hv₄ hg h₄ hgrad
  have h₀ := hR.2.trans (div_le_self hB.le ha')
  have h₄' := (pairing_bound hR.1.1 hm').trans
    (mul_le_mul h₀ hL₂ (size_nonneg _ _ _) hB.le)
  exact (abs_force_sum α h₁ h₂' h₃ h₄').trans_eq (by dsimp [L]; ring)

end ExteriorFlow
