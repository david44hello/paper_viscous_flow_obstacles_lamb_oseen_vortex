-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.BackPair
public import ExteriorFlow.FluxSquare
public import ExteriorFlow.FormTools
public import ExteriorFlow.FromFields
public import ExteriorFlow.ScalarForm

/-! # Estimates against the backward Stokes orbit -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}
    {S : ℝ → Field → Field}

def OrbitIdentity (Ω : Region) (χ : Plane → ℝ) (α : ℝ)
    (v : PathField) (S : ℝ → Field → Field) : Prop :=
  ∀ s ≥ 0, ∀ t > s, ∀ φ, formSpace Ω φ →
    IntervalIntegrable (backwardTest Ω S (flux χ α v) (vortexForce χ α) t φ) volume s t ∧
    dotIntegral Ω (v t) φ = dotIntegral Ω (S (t-s) (v s)) φ +
      ∫ r in s..t, backwardTest Ω S (flux χ α v) (vortexForce χ α) t φ r

theorem orbit_identity (ht : HeatTesting Ω S)
    (hr : RemainderData Ω χ) (ha : VortexEstimates Ω χ A)
    (hs : Solution Ω χ α v₀ v) (hl : Ladyzhenskaya Ω)
    (he : LinearEquation Ω v (flux χ α v) (vortexForce χ α)) :
    OrbitIdentity Ω χ α v S := by
  obtain ⟨B,hB,hR⟩ := hr
  have hx := hs.noSlip.mono fun _ h => h.1
  have hp : EnergyPath Ω v := ⟨hs.finite,hs.continuous,hx,
    gradient_square_control (solution_profiles hs) hx⟩
  refine ht.formula _ _ _ hp (perturbation_flux_square hs ha hl)
    (fun t h => scalar_energy (hR t h).1 α) ?_ he
  intro T _
  refine ⟨|α| * B,?_⟩
  intro t h
  have hle := (hR t h.1).2.trans (div_le_self hB.le (by linarith [h.1]))
  unfold vortexForce size
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

theorem forcing_nonneg (ha : 0 < A) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ forcingSize Ω χ α v A r := add_nonneg (size_nonneg _ _ _) (by positivity)

theorem backward_pointwise (ht : HeatTesting Ω S)
    (ha : VortexEstimates Ω χ A) (hx : ∀ r > 0, formSpace Ω (v r))
    (hl : Ladyzhenskaya Ω) (α : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (φ : Field) (hφ : formSpace Ω φ) (r : ℝ) (hr : r ∈ Ioo s t) :
    |backwardTest Ω S (flux χ α v) (vortexForce χ α) t φ r| ≤
      forcingSize Ω χ α v A r * size Ω 2 (grad Ω (S (t-r) φ)) := by
  obtain ⟨_,_,hL⟩ := hl
  have hpos := hs.trans_lt hr.1
  have hf := (flux_four α (hL _ (hx r hpos)).1 (ha.fourth r hpos).1).1
  exact backward_bound hr.2 hpos.le ht ha hf hφ

theorem orbit_dual (ht : HeatTesting Ω S) (hS : StokesEvolution Ω S)
    (ha : VortexEstimates Ω χ A) (hx : ∀ r > 0, formSpace Ω (v r))
    (hl : Ladyzhenskaya Ω) (hs : Solution Ω χ α v₀ v) (he : OrbitIdentity Ω χ α v S)
    {t : ℝ} (ht₀ : 0 < t) {φ : Field} (hφ : formSpace Ω φ) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 t ∧
    (∀ᵐ r ∂volume.restrict (Ioo 0 t), |g r| ≤
      forcingSize Ω χ α v A r * size Ω 2 (grad Ω φ)) ∧
    dotIntegral Ω (v t) φ = dotIntegral Ω (S t v₀) φ + ∫ r in (0:ℝ)..t, g r := by
  obtain ⟨hi,hid⟩ := he 0 le_rfl t ht₀ φ hφ
  refine ⟨_,hi,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (backward_pointwise ht ha hx hl α le_rfl φ hφ r hr).trans
      (mul_le_mul_of_nonneg_left (ht.form _ hφ _ (sub_pos.mpr hr.2)) (forcing_nonneg ha.positive hr.1.le))
  · rw [sub_zero] at hid
    apply hid.trans
    apply congrArg (fun a => a + _)
    apply integral_congr_ae
    filter_upwards [hS.congr _ _ (hs.finite 0 le_rfl) hs.initial t ht₀.le] with x heq
    rw [heq]

end ExteriorFlow
