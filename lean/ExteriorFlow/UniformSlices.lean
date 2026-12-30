-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.SliceCompactness

/-! # Uniform local convergence on every positive time interval -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open Metric

/-- Uniform estimates are needed only away from the initial time, and only
eventually along the sequence of scales. -/
structure Controlled (F : ℕ → PathField) (C : ℝ) : Prop where
  positive : 0 < C
  bounds : ∀ t > 0, ∀ᶠ k in atTop, SpatialBounds (F k t) C (C / Real.sqrt t)
  modulus : ∀ t > 0, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ k in atTop, ∀ s, |s-t| < δ → 0 < s ∧ energySpace univ (F k s) ∧
      l2dist univ (F k s) (F k t) ≤ ε

def SliceLimit (F : ℕ → PathField) (V : PathField) (C : ℝ) (U : Ultrafilter ℕ) : Prop :=
  ∀ t > 0, SpatialBounds (V t) C (C / Real.sqrt t) ∧ ∀ R : ℝ,
    Tendsto (fun k => restrictField R (F k t)) U.toFilter (𝓝 (restrictField R (V t)))

variable {C : ℝ} {F : ℕ → PathField} {V : PathField} {U : Ultrafilter ℕ}

theorem choose_slices (hr : SpatialRellich) (hb : Controlled F C) (hu : U.toFilter ≤ atTop) :
    ∃ V, SliceLimit F V C U := by
  classical
  have h (s : Ioi (0:ℝ)) := sample_extraction (F := fun k => F k s.1)
    hr hb.positive (div_pos hb.positive (Real.sqrt_pos.2 s.2))
    ((hb.bounds s.1 s.2).filter_mono hu)
  choose f hf using h
  refine ⟨fun t => if ht : 0 < t then f ⟨t,ht⟩ else 0, ?_⟩
  intro t ht
  simpa only [dite_eq_left ht] using hf ⟨t,ht⟩

theorem slice_continuous (hb : Controlled F C) (hu : U.toFilter ≤ atTop)
    (hl : SliceLimit F V C U) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun r => inL2 univ (V r)) t := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hm⟩ := hb.modulus t ht (ε/2) (by positivity)
  refine ⟨min δ t,lt_min hδ ht,?_⟩
  intro s hs
  rw [Real.dist_eq] at hs
  have hs' := lt_of_lt_of_le hs (min_le_left _ _)
  have hpos : 0 < s := by linarith [neg_le_abs (s-t),lt_of_lt_of_le hs (min_le_right _ _)]
  have hsv := (hl _ hpos).1.1
  have htv := (hl _ ht).1.1
  rw [← l2dist_eq hsv.1 htv.1]
  refine lt_of_le_of_lt (l2dist_of_balls hsv htv (half_pos hε).le ?_) (half_lt_self hε)
  intro R
  rw [l2dist_eq (finite_restrict hsv _) (finite_restrict htv _)]
  apply le_of_tendsto (((hl _ hpos).2 R).dist ((hl _ ht).2 R))
  filter_upwards [hm.filter_mono hu,(hb.bounds t ht).filter_mono hu] with k hk hk'
  obtain ⟨_,hsf,hst⟩ := hk s hs'
  have hle := (l2dist_mono hsf hk'.1 (subset_univ (ball (0 : Plane) R))).trans hst
  rw [l2dist_eq (finite_restrict hsf _) (finite_restrict hk'.1 _)] at hle
  exact hle

private theorem local_small (hb : Controlled F C) (hu : U.toFilter ≤ atTop)
    (hl : SliceLimit F V C U) {t : ℝ} (ht : 0 < t) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in U.toFilter ×ˢ 𝓝 t, energySpace univ (F p.1 p.2) ∧
      l2dist (ball 0 R) (F p.1 p.2) (V p.2) < ε := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hm⟩ := hb.modulus t ht _ he3
  have hs := (hl t ht).2 R
  have hv := slice_continuous hb hu hl ht
  refine eventually_prod_iff.mpr ⟨_,
    ((hm.filter_mono hu).and ((hb.bounds t ht).filter_mono hu)).and
      (Metric.tendsto_nhds.mp hs _ he3), _,
    (show ∀ᶠ r in 𝓝 t, r ∈ ball t δ from Metric.ball_mem_nhds t hδ).and
      (Metric.tendsto_nhds.mp hv.tendsto _ he3), ?_⟩
  rintro k ⟨⟨hk,hft⟩,h₁⟩ s ⟨hsδ,h₂⟩
  rw [Metric.mem_ball,Real.dist_eq] at hsδ
  obtain ⟨hs,hfs,hst⟩ := hk s hsδ
  have hvs := (hl s hs).1.1
  have hvt := (hl t ht).1.1
  rw [← l2dist_eq hvs.1 hvt.1] at h₂
  have hl₁ := (l2dist_mono hfs hft.1 (subset_univ (ball (0:Plane) R))).trans hst
  have hl₂ := (l2dist_mono hvs hvt (subset_univ (ball (0:Plane) R))).trans_lt h₂
  rw [l2dist_eq (finite_restrict hfs _) (finite_restrict hft.1 _)] at hl₁
  rw [l2dist_eq (finite_restrict hvs _) (finite_restrict hvt _)] at hl₂
  refine ⟨hfs,?_⟩
  change l2dist (ball 0 R) (F k s) (V s) < ε
  rw [l2dist_eq (finite_restrict hfs _) (finite_restrict hvs _)]
  unfold restrictField at h₁
  rw [dist_comm] at hl₂
  apply lt_of_le_of_lt (dist_triangle _ (inL2 (ball 0 R) (F k t)) _)
  linarith only [hl₁,h₁,hl₂,dist_triangle (inL2 (ball 0 R) (F k t))
    (inL2 (ball 0 R) (V t)) (inL2 (ball 0 R) (V s))]

theorem uniform_slice_limit (hb : Controlled F C) (hu : U.toFilter ≤ atTop)
    (hl : SliceLimit F V C U) {s : ℝ} (hs : 0 < s) (t R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in U.toFilter, ∀ r ∈ Icc s t, energySpace univ (F k r) ∧
      l2dist (ball 0 R) (F k r) (V r) < ε := by
  have h : ∀ᶠ p in U.toFilter ×ˢ 𝓝ˢ (Icc s t), energySpace univ (F p.1 p.2) ∧
      l2dist (ball 0 R) (F p.1 p.2) (V p.2) < ε :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall
      (fun _ hr => local_small hb hu hl (hs.trans_le hr.1) R he)
  exact h.curry.mono fun _ h' => h'.self_of_nhdsSet

end ExteriorFlow
