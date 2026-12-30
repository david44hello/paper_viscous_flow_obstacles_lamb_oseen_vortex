-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.EssentialSup
public import ExteriorFlow.ProjectionPair

/-! # Detect an essential supremum by integrable tests of finite energy -/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {u f : Field} {K : ℝ}

theorem bounded_pairing (hu : MemLp u 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) (h₁ : Integrable f (volume.restrict Ω))
    (hb : ∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ K) :
    dotIntegral Ω u f ≤ K * ∫ x in Ω, ‖f x‖ := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_field_inner hu hf) (h₁.norm.const_mul K) ?_
  filter_upwards [hb] with x hx
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem bounded_of_pairings (hu : MemLp u 2 (volume.restrict Ω)) (hK : 0 ≤ K)
    (hp : ∀ f, MemLp f 2 (volume.restrict Ω) → Integrable f (volume.restrict Ω) →
      dotIntegral Ω u f ≤ K * ∫ x in Ω, ‖f x‖) :
    MemLp u ⊤ (volume.restrict Ω) ∧ lpNorm u ⊤ (volume.restrict Ω) ≤ K := by
  let μ := (volume : Measure Plane).restrict Ω
  have hi : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hi₁ (s : Set Plane) (hs : μ s < ⊤) : IntegrableOn u s μ := by
    have : IsFiniteMeasure (μ.restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
    exact (hu.mono_measure (show μ.restrict s ≤ μ from Measure.restrict_le_self)).integrable
      (by norm_num)
  have he : 0 ≤ᵐ[μ] (fun x => K * ‖u x‖ - ‖u x‖ ^ 2) := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s _ hs => ((hi₁ s hs).norm.const_mul K).sub hi.integrableOn) ?_
    intro s hs ht
    have h := hp (s.indicator u) (hu.indicator hs.nullMeasurableSet) ((hi₁ s ht).integrable_indicator hs)
    have h₁ : (fun x => inner ℝ (u x) (s.indicator u x)) = s.indicator (fun x => ‖u x‖^2) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    have h₂ : (fun x => ‖s.indicator u x‖) = s.indicator (fun x => ‖u x‖) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [dotIntegral,h₁,h₂,integral_indicator hs,integral_indicator hs] at h
    rw [integral_sub ((hi₁ s ht).norm.const_mul K) hi.integrableOn,integral_const_mul]
    exact sub_nonneg.mpr h
  apply spatial_of_bound hK hu
  filter_upwards [he] with x hx
  change 0 ≤ K * ‖u x‖ - ‖u x‖ ^ 2 at hx
  nlinarith [norm_nonneg (u x)]

end ExteriorFlow
