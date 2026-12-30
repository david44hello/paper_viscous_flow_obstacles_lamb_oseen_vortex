-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.VortexBound
public import ExteriorFlow.GradientCorrection
public import ExteriorFlow.FormSub
public import ExteriorFlow.ScalarForm

/-! # Norm-attaining test from the low spectral component -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem band_size_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Region) {c : ℝ} (hc : 0 ≤ c) (v : Plane → E) :
    size Ω 2 (c • v) = c * size Ω 2 v := by
  unfold size
  rw [lpNorm_const_smul]
  change ‖c‖ * lpNorm v (ENNReal.ofReal 2) (volume.restrict Ω) = _
  rw [Real.norm_eq_abs, abs_of_nonneg hc]

theorem normalized_band {Ω : Region} (ho : IsOpen Ω) {f p : Field}
    (_hf : energySpace Ω f) (hp : formSpace Ω p)
    (hpair : dotIntegral Ω f p = size Ω 2 p ^ 2)
    {l : ℝ} (hl : 0 < l)
    (hg : size Ω 2 (grad Ω p) ^ 2 ≤ l * size Ω 2 p ^ 2) :
    ∃ φ, formSpace Ω φ ∧ size Ω 2 φ ≤ 1 ∧ size Ω 2 (grad Ω φ) ≤ Real.sqrt l ∧
      dotIntegral Ω f φ = size Ω 2 p := by
  have hs := size_nonneg Ω 2 p
  have hgrad : size Ω 2 (grad Ω p) ≤ Real.sqrt l * size Ω 2 p := by
    calc
      size Ω 2 (grad Ω p) = Real.sqrt (size Ω 2 (grad Ω p) ^ 2) :=
        (Real.sqrt_sq (size_nonneg Ω 2 (grad Ω p))).symm
      _ ≤ Real.sqrt (l * size Ω 2 p ^ 2) := Real.sqrt_le_sqrt hg
      _ = Real.sqrt l * size Ω 2 p := by
        rw [Real.sqrt_mul hl.le, Real.sqrt_sq hs]
  by_cases hz : size Ω 2 p = 0
  · refine ⟨p, hp, ?_, ?_, ?_⟩
    · rw [hz]
      exact zero_le_one
    · rw [hz, mul_zero] at hgrad
      exact hgrad.trans (Real.sqrt_nonneg l)
    · rw [hpair, hz]
      norm_num
  let c : ℝ := (size Ω 2 p)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hs
  have hcp : c * size Ω 2 p = 1 := inv_mul_cancel₀ hz
  have hφ := scalar_form ho hp c
  have hG := grad_of_exists hφ.2.1
  have hGc := weakJac_const_smul (grad_of_exists hp.2.1) c
  have heq := weakJac_unique ho hG hGc
  refine ⟨c • p, hφ, ?_, ?_, ?_⟩
  · rw [band_size_smul Ω hc p, hcp]
  · calc
      size Ω 2 (grad Ω (c • p)) ≤ size Ω 2 (c • grad Ω p) := by
        have hle := size_two_add_smul_le hGc.1 hG.1 hG.1 (0 : ℝ) (by
          rw [zero_smul, add_zero]
          exact heq)
        simpa only [abs_zero, zero_mul, add_zero] using hle
      _ = c * size Ω 2 (grad Ω p) := band_size_smul Ω hc _
      _ ≤ c * (Real.sqrt l * size Ω 2 p) :=
        mul_le_mul_of_nonneg_left hgrad hc
      _ = Real.sqrt l := by
        rw [mul_left_comm, hcp, mul_one]
  · calc
      dotIntegral Ω f (c • p) = c * dotIntegral Ω f p := by
        unfold dotIntegral
        simp only [Pi.smul_apply, inner_smul_right, integral_const_mul]
      _ = size Ω 2 p := by
        rw [hpair, sq, ← mul_assoc, hcp, one_mul]

end ExteriorFlow
