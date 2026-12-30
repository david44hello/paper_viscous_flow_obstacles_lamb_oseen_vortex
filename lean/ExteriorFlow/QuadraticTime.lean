-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress
public import ExteriorFlow.EnergyForm

/-! # Local square control of the nonlinear part of the stress -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma fourth_add_le (a b : ℝ) :
    (a + b)^4 ≤ 8 * (a^4 + b^4) := by
  have h : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
    nlinarith [sq_nonneg (a - b)]
  calc
    (a + b)^4 = ((a + b)^2)^2 := by ring
    _ ≤ (2 * (a^2 + b^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ ≤ 8 * (a^4 + b^4) := by
      nlinarith [sq_nonneg (a^2 - b^2)]

theorem quadratic_control {Ω : Region} {χ : Plane → ℝ} {α A : ℝ}
    {v : PathField} (ha : 0 < A)
    (hu : ∀ t ≥ 0, MemLp (truncated χ t) 4 (volume.restrict Ω) ∧ size Ω 4 (truncated χ t) ≤ A)
    (hq : ∀ T > 0, ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (v t) 4 (volume.restrict Ω) ∧
        size Ω 4 (v t)^4 ≤ g t) :
    SquareControl Ω (fun t => quadratic (velocity χ α v t)) := by
  intro T hT
  obtain ⟨g, hg, hvg⟩ := hq T hT
  have hc : IntervalIntegrable (fun _ : ℝ => (|α| * A)^4) volume 0 T :=
    intervalIntegrable_const
  refine ⟨fun t => 8 * ((|α| * A)^4 + g t), (hc.add hg).const_mul 8, ?_⟩
  have hmem : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Ioo 0 T :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hvg, hmem] with t hvt ht
  obtain ⟨hv, hvbound⟩ := hvt
  obtain ⟨hu4, hubound⟩ := hu t ht.1.le
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h4 : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  let := four_four
  have hαu : MemLp (α • truncated χ t) 4 (volume.restrict Ω) :=
    hu4.const_smul α
  have hw : MemLp (velocity χ α v t) 4 (volume.restrict Ω) :=
    hαu.add hv
  have hvel : size Ω 4 (velocity χ α v t) ≤ |α| * A + size Ω 4 (v t) := by
    unfold size velocity
    rw [h4]
    unfold size at hubound
    rw [h4] at hubound
    calc
      lpNorm (α • truncated χ t + v t) 4 (volume.restrict Ω)
          ≤ lpNorm (α • truncated χ t) 4 (volume.restrict Ω) +
            lpNorm (v t) 4 (volume.restrict Ω) := by
              exact lpNorm_add_le hαu (by norm_num)
      _ = |α| * lpNorm (truncated χ t) 4 (volume.restrict Ω) +
            lpNorm (v t) 4 (volume.restrict Ω) := by
              have habs : (↑‖α‖₊ : ℝ) = |α| := by
                change ‖α‖ = |α|
                exact Real.norm_eq_abs α
              rw [lpNorm_const_smul, habs]
      _ ≤ |α| * A + lpNorm (v t) 4 (volume.restrict Ω) :=
        add_le_add (mul_le_mul_of_nonneg_left hubound (abs_nonneg α)) le_rfl
  obtain ⟨hquad, hquadbound⟩ := tensor_estimate hw hw
  refine ⟨hquad, ?_⟩
  have hs : size Ω 2 (quadratic (velocity χ α v t)) ≤
      (|α| * A + size Ω 4 (v t))^2 := by
    calc
      size Ω 2 (quadratic (velocity χ α v t))
          ≤ size Ω 4 (velocity χ α v t) * size Ω 4 (velocity χ α v t) := by
            unfold size
            rw [h2, h4]
            exact hquadbound
      _ ≤ (|α| * A + size Ω 4 (v t))^2 := by
        rw [pow_two]
        exact mul_le_mul hvel hvel (size_nonneg _ _ _)
          (add_nonneg (mul_nonneg (abs_nonneg α) ha.le) (size_nonneg _ _ _))
  calc
    size Ω 2 (quadratic (velocity χ α v t))^2
        ≤ ((|α| * A + size Ω 4 (v t))^2)^2 :=
          pow_le_pow_left₀ (size_nonneg _ _ _) hs 2
    _ = (|α| * A + size Ω 4 (v t))^4 := by ring
    _ ≤ 8 * ((|α| * A)^4 + size Ω 4 (v t)^4) :=
      fourth_add_le _ _
    _ ≤ 8 * ((|α| * A)^4 + g t) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hvbound) (by norm_num)

end ExteriorFlow
