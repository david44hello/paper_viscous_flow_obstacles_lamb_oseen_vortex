-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.FormTools
public import ExteriorFlow.SquareSub
public import ExteriorFlow.WeakDrive
public import ExteriorFlow.WeakPair
public import ExteriorFlow.TestPairing
public import ExteriorFlow.TruncatedJac
public import ExteriorFlow.QuadraticTime
public import ExteriorFlow.L4Time
public import ExteriorFlow.FormSub
public import ExteriorFlow.EnergyPathSub
public import ExteriorFlow.FreezeGradient

/-! # Flux control for weak energy testing -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v w : PathField}

theorem jac_smul {u : Field} (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    jac (c • u) = c • jac u := by
  funext x
  ext ij
  have h := ((hu.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
  unfold jac
  rw [h]
  rfl

theorem grad_velocity (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) {u : Field} (h : formSpace Ω u) :
    grad Ω (α • truncated χ t + u) =ᵐ[volume.restrict Ω]
      α • jac (truncated χ t) + grad Ω u := by
  have hb := smooth_truncated hχ ht
  have hi : MemLp (jac (α • truncated χ t)) 2 (volume.restrict Ω) := by
    rw [jac_smul hb]
    exact (ha.gradient t ht).1.const_smul α
  have hw := smooth_sum_weakJac (f := α • truncated χ t) h.1.1 h.2.1 (hb.const_smul α) hi
  rw [jac_smul hb] at hw
  exact weakJac_unique ho (grad_of_exists ⟨_,hw⟩) hw

theorem velocity_square (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    (hs : Solution Ω χ α v₀ v) : SquareControl Ω (fun t => grad Ω (velocity χ α v t)) := by
  have hu : SquareControl Ω (fun t => α • jac (truncated χ t)) := by
    intro T _
    refine ⟨fun _ => α^2*A, intervalIntegrable_const, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    obtain ⟨hi,hb⟩ := ha.gradient r hr.1.le
    refine ⟨hi.const_smul α,?_⟩
    have hle := hb.trans (div_le_self ha.positive.le (by linarith [hr.1]))
    unfold size at hle ⊢
    rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hx := gradient_square_control (solution_profiles hs) (hs.noSlip.mono fun _ h => h.1)
  apply time_control_congr (square_control_add hu hx)
  filter_upwards [hs.noSlip,ae_restrict_mem measurableSet_Ioi] with t ht ht'
  exact (grad_velocity ho hχ ha α (le_of_lt ht') ht.1).symm

theorem velocity_forcing (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    (hl : Ladyzhenskaya Ω) (hs : Solution Ω χ α v₀ v) :
    SquareControl Ω (nsTensor Ω (velocity χ α v)) ∧
    Driven Ω (velocity χ α v) (nsTensor Ω (velocity χ α v)) := by
  have hq := quadratic_control (α := α) ha.positive ha.local_fourth (quartic_majorant hs hl)
  have hu := velocity_square ho hχ ha hs
  exact ⟨square_control_sub hq hu,driven_from_ns hs.equation hq hu⟩

theorem difference_energy_rule (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hl : Ladyzhenskaya Ω) (hr : EnergyRule Ω)
    (hv : Solution Ω χ α v₀ v) (hw : Solution Ω χ α v₀ w) {T : ℝ} (ht : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (energy Ω (w-v)) 0 T ∧
    ∀ᵐ r ∂volume.restrict (Ioo 0 T), deriv (energy Ω (w-v)) r / 2 =
      fieldPair Ω (nsTensor Ω (velocity χ α w) r - nsTensor Ω (velocity χ α v) r)
        (w r-v r) := by
  obtain ⟨h₁,hd₁⟩ := velocity_forcing ho hχ ha hl hw
  obtain ⟨h₂,hd₂⟩ := velocity_forcing ho hχ ha hl hv
  have hd := driven_difference hd₁ hd₂ h₁ h₂
    (velocity_test_integrable hχ hw.finite) (velocity_test_integrable hχ hv.finite)
  have he : velocity χ α w - velocity χ α v = w-v := by
    funext t
    simp [velocity]
  rw [he] at hd
  have hp := difference_path hv hw (fun _ _ => energy_space_sub) (fun _ _ => form_space_sub ho)
  exact (hr _ _ hp (square_control_sub h₁ h₂) hd T ht).2

end ExteriorFlow
