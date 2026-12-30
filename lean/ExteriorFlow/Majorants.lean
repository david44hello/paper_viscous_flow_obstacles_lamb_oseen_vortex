-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Stress
public import ExteriorFlow.Duhamel

/-! # The same perturbation tensor gives both time majorants -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}
    {S : ℝ → Field → Field}

private theorem stress_arithmetic {B K p q a w : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 < w)
    (hB : B ≤ K) (ha : 2*|α| * a ≤ K) :
    B*p*q + 2*|α| * (a/w)*p ≤ K * (p * (q + 1/w)) := by
  have h₁ := mul_le_mul_of_nonneg_right hB (mul_nonneg hp hq)
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ p * w⁻¹ by positivity)
  simp only [div_eq_mul_inv]
  linarith only [h₁,h₂]

theorem stress_majorant (ha : VortexEstimates Ω χ A)
    (hX : ∀ t > 0, formSpace Ω (v t)) (hL : Ladyzhenskaya Ω)
    (α : ℝ) (v₀ : Field) :
    ∃ K : ℝ, 0 < K ∧ size Ω 2 v₀ ≤ K ∧
      ∀ t > 0, forcingSize Ω χ α v A t ≤ envelope (energy Ω v) (enstrophy Ω v) K t := by
  obtain ⟨B,hB,hL⟩ := hL
  let K := B + 2*|α| * A + size Ω 2 v₀
  have hA := ha.positive
  have hN := size_nonneg Ω 2 v₀
  have h₀ : 0 ≤ |α| * A := by positivity
  refine ⟨K,by unfold K; positivity,by unfold K; linarith,?_⟩
  intro t ht
  obtain ⟨h4,hq⟩ := hL _ (hX t ht)
  have hF := flux_uniform α hA.le ht h4 (hX t ht).1.1 ha
  unfold forcingSize envelope stress energy enstrophy
  rw [Real.sqrt_sq (size_nonneg _ _ _),Real.sqrt_sq (size_nonneg _ _ _)]
  refine add_le_add (hF.trans ((add_le_add hq le_rfl).trans ?_)) ?_
  · exact stress_arithmetic (size_nonneg _ _ _) (size_nonneg _ _ _)
      (by unfold weight; positivity) (by unfold K; linarith) (by unfold K; linarith)
  · exact div_le_div_of_nonneg_right (by unfold K; linarith) (by positivity)

theorem load_majorant (ha : VortexEstimates Ω χ A)
    (hX : ∀ t > 0, formSpace Ω (v t)) (hL : Ladyzhenskaya Ω)
    (α : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t > 0,
      forcingSize Ω χ α v A t ≤ load K (fun r => size Ω 4 (v r)) t := by
  obtain ⟨_,_,hL⟩ := hL
  let K := 1 + 2*|α| * A
  have hA := ha.positive
  have h₀ : 0 ≤ |α| * A := by positivity
  refine ⟨K, by unfold K; positivity,?_⟩
  intro t ht
  obtain ⟨hu,hb⟩ := ha.fourth t ht
  have hf := (flux_four α (hL _ (hX t ht)).1 hu).2
  have hn := size_nonneg Ω 4 (v t)
  unfold forcingSize load
  apply add_le_add (hf.trans (add_le_add le_rfl ?_))
  · exact div_le_div_of_nonneg_right (by unfold K; linarith) (by positivity)
  · have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*|α| by positivity)) hn
    have h2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 2*|α| * A ≤ K by unfold K; linarith) hn)
      (show 0 ≤ t ^ ((1:ℝ)/4) by positivity)
    exact h1.trans (le_trans (le_of_eq (by ring)) h2)

theorem estimates_of_source (hs : Solution Ω χ α v₀ v)
    (ha : VortexEstimates Ω χ A) (hX : ∀ t > 0, formSpace Ω (v t))
    (hL : Ladyzhenskaya Ω) (hd : SourceEstimates Ω χ α v₀ v S A) :
    DualDuhamel Ω v₀ v S ∧ EnergyDuhamel Ω v₀ v S := by
  obtain ⟨K,hK,hv,h⟩ := stress_majorant ha hX hL α v₀
  obtain ⟨B,hB,h'⟩ := load_majorant ha hX hL α
  exact ⟨dual_from_source (solution_profiles hs) hd hK hv h, energy_from_source hd ha.positive hB h'⟩

end ExteriorFlow
