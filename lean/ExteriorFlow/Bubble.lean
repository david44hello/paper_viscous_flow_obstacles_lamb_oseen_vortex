-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits

/-! # Strong local convergence preserves a fixed amount of mass -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem mass_not_zero {Ω : Region} {v V : PathField} {T : ℕ → ℝ}
    {z : ℕ → Plane} (hl : LocalLimit Ω v T z V) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (h : ∀ᶠ k in atTop, δ ≤ mass (rescaled Ω v (T k) (z k) 1) 0 R) :
    ¬ V 1 =ᵐ[volume] 0 := by
  intro hzero
  obtain ⟨k, hk, hstrong⟩ :=
    (h.and (hl.strong 1 zero_lt_one 1 le_rfl R hR
      (Real.sqrt δ) (Real.sqrt_pos.mpr hδ))).exists
  obtain ⟨hf, hsmall⟩ := hstrong 1 ⟨le_rfl, le_rfl⟩
  let B : Region := Metric.ball 0 R
  let f : Field := rescaled Ω v (T k) (z k) 1
  have hzeroB : V 1 =ᵐ[volume.restrict B] 0 :=
    ae_restrict_of_ae hzero
  have heq : f =ᵐ[volume.restrict B] f - V 1 := by
    filter_upwards [hzeroB] with x hx
    change V 1 x = 0 at hx
    change f x = f x - V 1 x
    rw [hx, sub_zero]
  have hs : size B 2 f = size B 2 (f - V 1) := by
    unfold size lpNorm
    rw [eLpNorm_congr_ae heq]
  change size B 2 (f - V 1) < Real.sqrt δ at hsmall
  rw [← hs] at hsmall
  change δ ≤ size B 2 f ^ 2 at hk
  exact (not_lt_of_ge hk) ((Real.lt_sqrt (size_nonneg B 2 f)).mp hsmall)

end ExteriorFlow
