-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Stress
public import ExteriorFlow.FreezeGradient

/-! # Deriving the frozen differential inequality from the energy identity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}

/-- The remaining PDE integration by parts. The final time is fixed before testing. -/
def FrozenIdentity (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v : PathField) : Prop :=
  ∀ t ≥ 0,
    let w := frozen χ α v t
    AbsolutelyContinuousOnInterval (energy Ω w) 0 t ∧
    IntervalIntegrable (enstrophy Ω w) volume 0 t ∧
    ∀ᵐ r ∂volume.restrict (Ioo 0 t), deriv (energy Ω w) r / 2 + enstrophy Ω w r =
      -α * dotIntegral Ω (fun x => tensor (w r x) (w r x)) (jac (truncated χ t)) -
      α * dotIntegral Ω (jac (truncated χ t)) (grad Ω (w r))

theorem frozen_convection {t : ℝ} {w : Field} (ht : 0 ≤ t)
    (ha : VortexEstimates Ω χ A) (hw : MemLp w 2 (volume.restrict Ω)) :
    |dotIntegral Ω (fun x => tensor (w x) (w x)) (jac (truncated χ t))| ≤
      A / (1+t) * size Ω 2 w ^ 2 := by
  have hsq : (∫ x in Ω, ‖w x‖^2) = size Ω 2 w ^ 2 := by
    have h := dotIntegral_eq_inner hw hw
    rw [real_inner_self_eq_norm_sq,norm_toLp_eq_size hw] at h
    simpa only [dotIntegral,real_inner_self_eq_norm_sq] using h
  have hi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  rw [← hsq,← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [ha.pointwise_grad t ht] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [tensor_norm_eq,pow_two,mul_comm (A/(1+t))]
    exact mul_le_mul_of_nonneg_left hx (by positivity))

private theorem frozen_linear {t : ℝ} {G : Plane → Matrix2} (ht : 0 ≤ t)
    (ha : VortexEstimates Ω χ A) (hg : MemLp G 2 (volume.restrict Ω)) (α : ℝ) :
    2 * |α * dotIntegral Ω (jac (truncated χ t)) G| ≤
      size Ω 2 G ^ 2 + α^2*A/(1+t) := by
  obtain ⟨hu,hbound⟩ := ha.gradient t ht
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (pairing_bound hu hg) (abs_nonneg α)
  have hs : (|α| * size Ω 2 (jac (truncated χ t)))^2 ≤ α^2*A/(1+t) := by
    rw [mul_pow,sq_abs,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg α)
  have hsq := sq_nonneg (|α| * size Ω 2 (jac (truncated χ t)) - size Ω 2 G)
  linarith only [h,hs,hsq]

theorem frozen_test_of_identity (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (hv : Solution Ω χ α v₀ v) (ha : VortexEstimates Ω χ A)
    (hf : FrozenIdentity Ω χ α v) : FrozenTest Ω χ α v := by
  let K := 1 + 8 * α^2 * A + 2 * |α| * A
  have hA := ha.positive
  have h₀ : 0 ≤ α^2 * A := by positivity
  have h₁ : 0 ≤ |α| * A := by positivity
  have hK : 8 * α^2 * A ≤ K := by unfold K; linarith
  have hK' : 2 * |α| * A ≤ K := by unfold K; linarith
  refine ⟨K,by unfold K; positivity,?_⟩
  intro t ht
  obtain ⟨hwt,hd,hid⟩ := hf t ht
  have hX : ∀ᵐ s ∂volume.restrict (Ioo 0 t), formSpace Ω (v s) := by
    have hsub : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioi (0:ℝ)) :=
      Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
    filter_upwards [hv.noSlip.filter_mono (ae_mono hsub)] with s h
    exact h.1
  refine ⟨hwt,hd,?_,?_,?_⟩
  · intro s hs
    have hl := Real.log_le_log (by linarith [hs.1] : 0 < 1+s)
      (by linarith [hs.2] : 1+s ≤ 1+t)
    exact (frozen_initial (α := α) ha ht hs (hv.finite s hs.1)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hl)))
  · filter_upwards [hid,hX,ae_restrict_mem measurableSet_Ioo] with s he hs hr
    let w := frozen χ α v t s
    have hw : MemLp w 2 (volume.restrict Ω) := by
      have h := (ha.difference t ht s ⟨hr.1.le,hr.2.le⟩).1
      have heq : w = v s + α • (truncated χ s - truncated χ t) := by
        dsimp [w,frozen,velocity]
        rw [smul_sub]; abel
      rw [heq]
      exact hs.1.1.add (h.const_smul α)
    have hg := (grad_of_exists (frozen_dissipation (α := α) ho hχ ha hr.1.le hr.2.le hs).1).1
    have hlin := frozen_linear ht ha hg α
    have hconv := frozen_convection ht ha hw
    have hcon := (neg_le_abs (α * dotIntegral Ω (fun x => tensor (w x) (w x))
      (jac (truncated χ t)))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hconv (abs_nonneg _)))
    have he₁ := neg_le_abs (α * dotIntegral Ω (jac (truncated χ t)) (grad Ω w))
    have hh := mul_le_mul_of_nonneg_right hK'
      (show 0 ≤ (1+t)⁻¹ * size Ω 2 w ^ 2 by positivity)
    have hb := mul_le_mul_of_nonneg_right (show α^2 * A ≤ K by linarith)
      (show 0 ≤ (1+t)⁻¹ by positivity)
    simp only [energy,enstrophy,div_eq_mul_inv,w] at he hlin hcon he₁ hh ⊢
    linarith only [he,hlin,hcon,he₁,hh,hb]
  · filter_upwards [hX,ae_restrict_mem measurableSet_Ioo] with s hs hr
    exact (frozen_dissipation (α := α) ho hχ ha hr.1.le hr.2.le hs).2.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hK (by linarith [hr.1])))

end ExteriorFlow
