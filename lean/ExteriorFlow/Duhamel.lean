-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Elementary
public import ExteriorFlow.Conclusion

/-! # From the linear Duhamel estimates to the nonlinear majorants -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}
    {S : ℝ → Field → Field}

/-- Estimates obtained by applying the linear semigroup to the source.
The time integrals and their majorants are required to be integrable. -/
structure SourceEstimates (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field)
    (v : PathField) (S : ℝ → Field → Field) (A : ℝ) : Prop where
  dual : ∀ t > 0, ∀ φ, formSpace Ω φ → ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 t ∧
    (∀ᵐ r ∂volume.restrict (Ioo 0 t), |g r| ≤
      forcingSize Ω χ α v A r * size Ω 2 (grad Ω φ)) ∧
    dotIntegral Ω (v t) φ = dotIntegral Ω (S t v₀) φ + ∫ r in (0:ℝ)..t, g r
  norm : ∀ t ≥ 1,
    IntervalIntegrable (fun r => forcingSize Ω χ α v A r / Real.sqrt (t-r)) volume 0 t ∧
    size Ω 2 (v t) ≤ size Ω 2 (S t v₀) +
      ∫ r in (0:ℝ)..t, forcingSize Ω χ α v A r / Real.sqrt (t-r)

  restart : ∀ t ≥ 1, ∀ h > 0,
    IntervalIntegrable (fun r => forcingSize Ω χ α v A r / Real.sqrt (t+h-r)) volume t (t+h) ∧
    size Ω 2 (v (t+h) - v t) ≤ Real.sqrt h * Real.sqrt (enstrophy Ω v t) +
      ∫ r in t..t+h, forcingSize Ω χ α v A r / Real.sqrt (t+h-r)

theorem dual_from_source (hp : Profiles (energy Ω v) (enstrophy Ω v))
    (hs : SourceEstimates Ω χ α v₀ v S A) {K : ℝ} (hk : 0 < K) (hv : size Ω 2 v₀ ≤ K)
    (h : ∀ r > 0, forcingSize Ω χ α v A r ≤ envelope (energy Ω v) (enstrophy Ω v) K r) :
    DualDuhamel Ω v₀ v S := by
  refine ⟨K,hk,hv,?_⟩
  intro t ht
  refine ⟨stress_integrable hp t ht.le,?_⟩
  intro φ hφ
  obtain ⟨g,hg,hb,he⟩ := hs.dual t ht φ hφ
  refine ⟨g,hg,?_,he⟩
  filter_upwards [hb,ae_restrict_mem measurableSet_Ioo] with r hr hr'
  exact hr.trans (mul_le_mul_of_nonneg_right (h _ hr'.1) (size_nonneg _ _ _))

theorem energy_from_source (hs : SourceEstimates Ω χ α v₀ v S A)
    (ha : 0 < A) {K : ℝ} (hk : 0 < K)
    (h : ∀ r > 0, forcingSize Ω χ α v A r ≤ load K (fun s => size Ω 4 (v s)) r) :
    EnergyDuhamel Ω v₀ v S := by
  refine ⟨forcingSize Ω χ α v A, K, hk, ?_, h, hs.norm⟩
  intro t ht
  exact add_nonneg (size_nonneg _ _ _) (by positivity)

theorem large_force_decay (hb : Bounded Ω v)
    {K : ℝ} (hk : 0 < K)
    (h : ∀ r > 0, forcingSize Ω χ α v A r ≤ envelope (energy Ω v) (enstrophy Ω v) K r) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 1, Real.sqrt t * forcingSize Ω χ α v A t ≤ B := by
  obtain ⟨B,hB,he⟩ := envelope_bound hk hb
  exact ⟨B,hB,fun t ht => (mul_le_mul_of_nonneg_left (h t (by linarith))
    (Real.sqrt_nonneg _)).trans (he t ht)⟩

end ExteriorFlow
