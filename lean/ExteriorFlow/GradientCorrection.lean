-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.VortexBound

/-! # Weak derivative of the full velocity error -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem weakJac_const_smul {Ω : Region} {u : Field} {G : Plane → Matrix2}
    (hG : weakJac Ω u G) (a : ℝ) :
    weakJac Ω (a • u) (a • G) := by
  refine ⟨hG.1.const_smul a, ?_⟩
  intro φ hφ i j
  change (∫ x in Ω, (a * u x i) * partialAt j φ x) =
    -(∫ x in Ω, (a * G x (i,j)) * φ x)
  simp only [mul_assoc, integral_const_mul, hG.2 φ hφ i j, mul_neg]

private theorem size_two_eq {Ω : Region} {F : Plane → Matrix2}
    (_hF : MemLp F 2 (volume.restrict Ω)) :
    size Ω 2 F = (eLpNorm F 2 (volume.restrict Ω)).toReal := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  simp [size, lpNorm]

theorem size_two_add_smul_le {Ω : Region} {A B D : Plane → Matrix2}
    (hA : MemLp A 2 (volume.restrict Ω))
    (hB : MemLp B 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω))
    (a : ℝ) (heq : D =ᵐ[volume.restrict Ω] A + a • B) :
    size Ω 2 D ≤ size Ω 2 A + |a| * size Ω 2 B := by
  have haB : MemLp (a • B) 2 (volume.restrict Ω) := hB.const_smul a
  have hAfin : eLpNorm A 2 (volume.restrict Ω) ≠ ⊤ :=
    hA.eLpNorm_ne_top
  have haBfin : eLpNorm (a • B) 2 (volume.restrict Ω) ≠ ⊤ :=
    haB.eLpNorm_ne_top
  rw [size_two_eq hD, eLpNorm_congr_ae heq, size_two_eq hA, size_two_eq hB]
  calc
    _ ≤ (eLpNorm A 2 (volume.restrict Ω) +
        eLpNorm (a • B) 2 (volume.restrict Ω)).toReal := by
      apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAfin, haBfin⟩)
      exact eLpNorm_add_le (by norm_num)
    _ = _ := by
      rw [ENNReal.toReal_add hAfin haBfin, eLpNorm_const_smul,
        ENNReal.toReal_mul]
      simp [Real.norm_eq_abs]

private theorem err_eq_sub_correction (χ : Plane → ℝ) (α : ℝ)
    (v : PathField) (t : ℝ) :
    err α (velocity χ α v) t =
      v t - (-α) • (truncated χ t - theta t) := by
  rw [err, velocity, neg_smul, sub_neg_eq_add, smul_sub]
  abel

theorem gradient_correction {Ω : Region} (ho : IsOpen Ω) {χ : Plane → ℝ}
    (hχ : Cutoff Ω χ) {α : ℝ} {v : PathField}
    (hv : ∀ t > 0, formSpace Ω (v t))
    {C : ℝ} (hC : 0 < C)
    (hg : ∀ t ≥ 1, ∃ G, weakJac Ω (truncated χ t - theta t) G ∧ size Ω 2 G ≤ C/t) :
    (∀ t ≥ 1, ∃ G, weakJac Ω (err α (velocity χ α v) t) G) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 1, size Ω 2 (grad Ω (err α (velocity χ α v) t)) ≤
       size Ω 2 (grad Ω (v t)) + K/t := by
  obtain ⟨_, _, hcut⟩ := cutoff_lp_bound hχ 2 le_rfl
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hmain (t : ℝ) (ht : 1 ≤ t) :
      ∃ G, weakJac Ω (truncated χ t - theta t) G ∧
        size Ω 2 G ≤ C/t ∧
        weakJac Ω (err α (velocity χ α v) t) (grad Ω (v t) + α • G) := by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hvt := hv t ht0
    obtain ⟨G, hG, hsize⟩ := hg t ht
    have hmem : MemLp (truncated χ t - theta t) 2 (volume.restrict Ω) := by
      simpa only [htwo] using (hcut t ht).1
    refine ⟨G, hG, hsize, ?_⟩
    rw [err_eq_sub_correction]
    simpa only [neg_smul, sub_neg_eq_add] using
      weakJac_sub hvt.1.1 (hmem.const_smul (-α))
        (grad_of_exists hvt.2.1) (weakJac_const_smul hG (-α))
  constructor
  · intro t ht
    obtain ⟨G, _, _, he⟩ := hmain t ht
    exact ⟨grad Ω (v t) + α • G, he⟩
  · refine ⟨1 + |α| * C, by positivity, ?_⟩
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    obtain ⟨G, hG, hsize, he⟩ := hmain t ht
    have hgrad := grad_of_exists (hv t ht0).2.1
    have hex : ∃ F, weakJac Ω (err α (velocity χ α v) t) F := ⟨_, he⟩
    have hcan := grad_of_exists hex
    have hae := weakJac_unique ho hcan he
    calc
      size Ω 2 (grad Ω (err α (velocity χ α v) t))
          ≤ size Ω 2 (grad Ω (v t)) + |α| * size Ω 2 G :=
        size_two_add_smul_le hgrad.1 hG.1 hcan.1 α hae
      _ ≤ size Ω 2 (grad Ω (v t)) + |α| * (C/t) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsize (abs_nonneg α))
      _ ≤ size Ω 2 (grad Ω (v t)) + (1 + |α| * C)/t := by
        rw [← mul_div_assoc]
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht0.le)

end ExteriorFlow
