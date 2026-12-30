-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Bubble
public import ExteriorFlow.Translate
public import ExteriorFlow.ScaleTest
public import ExteriorFlow.ProjectionPair

/-! # The contradiction from loss of fourth-norm decay -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {α : ℝ} {v₀ : Field} {v V : PathField}
    {S : ℝ → Field → Field} {T : ℕ → ℝ} {z : ℕ → Plane}

private theorem trace_of_limit (hl : LocalLimit Ω v T z V)
    (hT : Zoom T) (ha : TestApproximation Ω v T V)
    (hden : DenseTests away) (hd : Tendsto (fun t => size Ω 2 (S t v₀)) atTop (𝓝 0))
    (hlo : LowFrequency Ω v₀ v S) : WeakTrace V := by
  obtain ⟨C,hC,hb⟩ := hl.bounded
  refine trace_by_approximation (D := {ψ | test away ψ}) hden hl.finite hC
    (fun t ht => (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
      (size_nonneg _ _ _))).trans (hb t ht))
    (fun t ht _ _ hφ hψ => pairing_difference (hl.finite t ht) hφ hψ) ?_
  exact scaled_test_limit hT ha hlo hd

theorem rescaled_limits_vanish (hT : Zoom T) {β : ℝ} (hz : Frame α z β)
    (hl : LocalLimit Ω v T z V) (hpass : LimitPassage Ω v α)
    (hden : DenseTests away) (hd : Tendsto (fun t => size Ω 2 (S t v₀)) atTop (𝓝 0))
    (hlo : LowFrequency Ω v₀ v S) (hu : PlaneUniqueness) :
    SameFlow univ (Ioi 0) V 0 := by
  obtain ⟨_,heq,ha⟩ := hpass T hT z β hz V hl
  have hplane : PlaneSolution β V :=
    ⟨hl.finite,hl.gradient,hl.continuous,hl.bounded,heq⟩
  exact hu β V hplane (trace_of_limit hl hT ha hden hd hlo)

private theorem contradict_mass {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT : Zoom T) {β : ℝ} (hz : Frame α z β)
    (hx : ∀ k, ∃ x, ‖x‖ ≤ R ∧ δ ≤ mass (rescaled Ω v (T k) (z k) 1) x 1)
    (hc : Compactness Ω v) (hp : LimitPassage Ω v α)
    (hden : DenseTests away) (hd : Tendsto (fun t => size Ω 2 (S t v₀)) atTop (𝓝 0))
    (hlo : LowFrequency Ω v₀ v S) (hu : PlaneUniqueness) : False := by
  obtain ⟨σ,V,hσ,hl⟩ := hc T hT z
  have hr : 0 < R+1 := by positivity
  have hbig : ∀ᶠ k in atTop, δ ≤ mass (rescaled Ω v ((T ∘ σ) k) ((z ∘ σ) k) 1) 0 (R+1) := by
    filter_upwards [hl.strong 1 zero_lt_one 1 le_rfl (R+1) hr 1 zero_lt_one] with k h
    obtain ⟨x,hxR,hm⟩ := hx (σ k)
    exact hm.trans (mass_mono (h 1 ⟨le_rfl,le_rfl⟩).1 hxR)
  have hzero := rescaled_limits_vanish (zoom_subseq hT hσ) (frame_subseq hz hσ)
    hl hp hden hd hlo hu
  apply mass_not_zero hl hδ hr hbig
  simpa using hzero 1 zero_lt_one

/-- Proposition 5.1 conditional on local interpolation, compactness,
passage of the equation and tests, and the whole-plane uniqueness argument. -/
theorem fourth_decay_of_limits
    (h4 : ∀ t ≥ 1, MemLp (v t) 4 (volume.restrict Ω))
    (hlocal : LocalInterpolation Ω v)
    (hc : Compactness Ω v) (hp : LimitPassage Ω v α)
    (hden : DenseTests away) (hd : Tendsto (fun t => size Ω 2 (S t v₀)) atTop (𝓝 0))
    (hlo : LowFrequency Ω v₀ v S) (hu : PlaneUniqueness) : FourthDecay Ω v := by
  refine ⟨h4,?_⟩
  change Tendsto (fourth Ω v) atTop (𝓝 0)
  by_contra hf
  obtain ⟨C,hC,hI⟩ := hlocal
  have hpos : ∀ t ≥ 1, 0 ≤ fourth Ω v t := by
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (size_nonneg _ _ _)
  obtain ⟨δ,hδ,T,x,hT,ht,hx⟩ := concentrated_sequence
    (m := fun t x => mass (rescaled Ω v t 0 1) x 1) hC hpos hI hf
  have hzoom : Zoom T := ⟨hT, ht⟩
  rcases centers x with ⟨R,hR,hxR⟩ | ⟨σ,hσ,hinf⟩
  · have hz : Frame α 0 α := Or.inl ⟨rfl,rfl⟩
    exact contradict_mass hδ hR hzoom hz (fun k => ⟨x k,hxR k,hx k⟩)
      hc hp hden hd hlo hu
  · have hz : Frame α (x ∘ σ) 0 := Or.inr ⟨hinf,rfl⟩
    apply contradict_mass hδ zero_lt_one (zoom_subseq hzoom hσ) hz _ hc hp hden hd hlo hu
    intro k
    exact ⟨0,by simp,(hx (σ k)).trans_eq (mass_translate _ _)⟩

end ExteriorFlow
