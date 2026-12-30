-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Cutoff
public import ExteriorFlow.Elementary

/-! # Comparison between the dissipations before and after freezing -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {A α : ℝ} {v : PathField}

theorem smooth_truncated (hχ : Cutoff Ω χ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (truncated χ t) :=
  hχ.smooth.smul (smooth_oseen (1+t) (by positivity))

theorem jac_sub {f g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    jac (f-g) = jac f - jac g := by
  funext x
  ext ij
  simp only [jac, fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem background_difference (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ G, weakJac Ω (truncated χ s - truncated χ t) G ∧ size Ω 2 G ^ 2 ≤ 4*A/(1+s) := by
  have ht := hs.trans hst
  have hf := smooth_truncated hχ hs
  have hg := smooth_truncated hχ ht
  obtain ⟨hi,h₁⟩ := ha.gradient s hs
  obtain ⟨hi',h₂⟩ := ha.gradient t ht
  refine ⟨_, smooth_weakJac (hf.sub hg) (by rw [jac_sub hf hg]; exact hi.sub hi'), ?_⟩
  rw [jac_sub hf hg]
  have hb : size Ω 2 (jac (truncated χ s) - jac (truncated χ t)) ≤
      size Ω 2 (jac (truncated χ s)) + size Ω 2 (jac (truncated χ t)) := by
    unfold size
    rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num,sub_eq_add_neg]
    exact (lpNorm_add_le hi (by norm_num)).trans_eq (by rw [lpNorm_neg])
  have h₂' := h₂.trans (div_le_div_of_nonneg_left ha.positive.le
    (by positivity : 0 < 1+s) (by linarith : 1+s ≤ 1+t))
  refine (pow_le_pow_left₀ (size_nonneg _ _ _) hb 2).trans ?_
  simp only [div_eq_mul_inv] at h₁ h₂' ⊢
  linarith only [h₁,h₂',sq_nonneg
    (size Ω 2 (jac (truncated χ s)) - size Ω 2 (jac (truncated χ t)))]

theorem frozen_dissipation (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hv : formSpace Ω (v s)) :
    (∃ G, weakJac Ω (frozen χ α v t s) G) ∧
      enstrophy Ω v s ≤ 2 * enstrophy Ω (frozen χ α v t) s + 8 * α^2 * A / (1+s) := by
  obtain ⟨G,hG,hb⟩ := background_difference hχ ha hs hst
  have hi := (ha.difference t (hs.trans hst) s ⟨hs,hst⟩).1
  have hg := grad_of_exists hv.2.1
  have he : frozen χ α v t s = v s - (-α) • (truncated χ s - truncated χ t) := by
    unfold frozen velocity
    rw [neg_smul, sub_neg_eq_add, smul_sub]
    abel
  have hx := weakJac_sub hv.1.1 (hi.const_smul (-α)) hg (weakJac_const_smul hG (-α))
  rw [← he] at hx
  have hform := grad_of_exists ⟨_,hx⟩
  have hid := weakJac_unique ho hform hx
  have hrev : grad Ω (v s) =ᵐ[volume.restrict Ω] grad Ω (frozen χ α v t s) + (-α) • G := by
    filter_upwards [hid] with x hh
    rw [Pi.add_apply,hh,Pi.sub_apply,sub_add_cancel]
  have hle := size_two_add_smul_le hform.1 hG.1 hg.1 (-α) hrev
  rw [abs_neg] at hle
  refine ⟨⟨_,hx⟩,?_⟩
  unfold enstrophy
  refine (pow_le_pow_left₀ (size_nonneg _ _ _) hle 2).trans ?_
  have hh : (|α| * size Ω 2 G)^2 = α^2 * size Ω 2 G^2 := by rw [mul_pow,sq_abs]
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hh, mul_le_mul_of_nonneg_left hb (sq_nonneg α),
    sq_nonneg (size Ω 2 (grad Ω (frozen χ α v t s)) - |α| * size Ω 2 G)]

end ExteriorFlow
