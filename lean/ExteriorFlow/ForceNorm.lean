-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.StrongLinear
public import ExteriorFlow.DriftInput
public import ExteriorFlow.TensorTriple

/-! # Dual bounds for the actual transport and remainder forces -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A B r : ℝ} {v : PathField}

def transportCost (Ω : Region) (α A B : ℝ) (v : PathField) (r : ℝ) :=
  lpNorm (v r) ⊤ (volume.restrict Ω) * size Ω 2 (grad Ω (v r)) +
    |α| * (A / weight r * size Ω 2 (grad Ω (v r)) +
      A / (1+r) * size Ω 2 (v r) + B / (1+r))

theorem cost_nonnegative (ha : 0 < A) (hb : 0 < B) (hr : 0 < r) (α : ℝ) (v : PathField) :
    0 ≤ transportCost Ω α A B v r := by
  have hn := size_nonneg Ω 2 (v r)
  have hg := size_nonneg Ω 2 (grad Ω (v r))
  have hm : 0 ≤ lpNorm (v r) ⊤ (volume.restrict Ω) := lpNorm_nonneg
  unfold transportCost weight
  positivity

theorem cost_bound (ha : 0 < A) (hb : 0 < B) (hr : 0 < r) (α : ℝ)
    {M K : ℝ} (hn : size Ω 2 (v r) ≤ M) (hg : size Ω 2 (grad Ω (v r)) ≤ M)
    (hm : lpNorm (v r) ⊤ (volume.restrict Ω) ≤ K) :
    transportCost Ω α A B v r ≤ K * M + |α| * (A * M + A * M + B) := by
  have ha' : 1 ≤ 1+r := le_add_of_nonneg_right hr.le
  have hw : 1 ≤ weight r := by simpa only [weight,Real.sqrt_one] using Real.sqrt_le_sqrt ha'
  have hk : 0 ≤ K := lpNorm_nonneg.trans hm
  unfold transportCost
  apply add_le_add (mul_le_mul hm hg (size_nonneg _ _ _) hk)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg α)
  exact add_le_add (add_le_add (mul_le_mul (div_le_self ha.le hw) hg (size_nonneg _ _ _) ha.le)
    (mul_le_mul (div_le_self ha.le ha') hn (size_nonneg _ _ _) ha.le))
    (div_le_self hb.le ha')

theorem abs_force_sum {p q r w P Q R W : ℝ} (α : ℝ) (hp : |p| ≤ P)
    (hq : |q| ≤ Q) (hr : |r| ≤ R) (hw : |w| ≤ W) :
    |-p + α * (-q - r + w)| ≤ P + |α| * (Q + R + W) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul]
  apply add_le_add hp (mul_le_mul_of_nonneg_left _ (abs_nonneg _))
  apply (abs_add_le _ _).trans
  rw [sub_eq_add_neg]
  refine add_le_add ((abs_add_le _ _).trans ?_) hw
  rw [abs_neg,abs_neg]
  exact add_le_add hq hr

theorem strong_force_norm (ha : VortexEstimates Ω χ A) (hr : 0 < r)
    (hR : energySpace Ω (remainder χ r) ∧ size Ω 2 (remainder χ r) ≤ B / (1+r))
    (hform : formSpace Ω (v r)) (hm : MemLp (v r) ⊤ (volume.restrict Ω))
    (α : ℝ) {φ : Field} (hφ : energySpace Ω φ) :
    |-advectionTest Ω φ (v r) (grad Ω (v r)) +
        α * (-advectionTest Ω φ (truncated χ r) (grad Ω (v r)) -
          advectionTest Ω φ (v r) (jac (truncated χ r)) + dotIntegral Ω (remainder χ r) φ)| ≤
      transportCost Ω α A B v r * size Ω 2 φ := by
  have hJ := (grad_of_exists hform.2.1).1
  have h₁ := advection_bound hφ.1 hm hJ le_rfl
  have h₂ := background_advection ha hr hφ.1 hJ
  have h₃ := bounded_matrix_test (div_nonneg ha.positive.le (by positivity : 0 ≤ 1+r))
    hφ.1 hform.1.1 (ha.pointwise_grad _ hr.le)
  have h₄ := (pairing_bound hR.1.1 hφ.1).trans (mul_le_mul_of_nonneg_right hR.2 (size_nonneg _ _ _))
  exact (abs_force_sum α h₁ h₂ h₃ h₄).trans_eq (by unfold transportCost; ring)

end ExteriorFlow
