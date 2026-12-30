-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Splitting the first moment of a spectral measure at a threshold -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem spectral_bands {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x)
    (hi : Integrable (fun x : ℝ => x) μ) {l : ℝ} (_hl : 0 < l) :
    μ.real univ = μ.real (Iic l) + μ.real (Ioi l) ∧
    (∫ x in Iic l, x ∂μ) ≤ l * μ.real (Iic l) ∧
    l * μ.real (Ioi l) ≤ ∫ x : ℝ, x ∂μ := by
  have hs : MeasurableSet (Iic l) := measurableSet_Iic
  have ht : MeasurableSet (Ioi l) := measurableSet_Ioi
  have hconst (s : Set ℝ) : (∫ _ in s, l ∂μ) = l * μ.real s := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · have hmass : (∫ _ in (univ : Set ℝ), (1 : ℝ) ∂μ) =
        (∫ _ in Iic l, (1 : ℝ) ∂μ) + ∫ _ in Ioi l, (1 : ℝ) ∂μ := by
      rw [Measure.restrict_univ, ← compl_Iic]
      exact (integral_add_compl hs (integrable_const (μ := μ) (1 : ℝ))).symm
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hmass
  · rw [← hconst (Iic l)]
    apply integral_mono_ae hi.integrableOn (integrable_const l)
    filter_upwards [ae_restrict_mem hs] with x hx
    exact mem_Iic.mp hx
  · have hsplit := integral_add_compl hs hi
    rw [compl_Iic] at hsplit
    have hnonneg : 0 ≤ ∫ x in Iic l, x ∂μ := by
      apply integral_nonneg_of_ae
      exact ae_restrict_of_ae (hp.mono fun _ hx => hx.le)
    rw [← hsplit, ← hconst (Ioi l)]
    refine le_trans ?_ (le_add_of_nonneg_left hnonneg)
    apply integral_mono_ae (integrable_const l) hi.integrableOn
    filter_upwards [ae_restrict_mem ht] with x hx
    exact (mem_Ioi.mp hx).le

end ExteriorFlow
