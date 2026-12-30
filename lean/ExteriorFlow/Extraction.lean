-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.UniformSlices

/-! # One subsequence on all compact time intervals and balls -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open Metric

variable {C : ℝ} {F : ℕ → PathField} {V : PathField} {U : Ultrafilter ℕ}

private theorem diagonal_slices (hb : Controlled F C) (hu : U.toFilter ≤ atTop)
    (hl : SliceLimit F V C U) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ s > 0, ∀ t ≥ s, ∀ R > 0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k in atTop, ∀ r ∈ Icc s t,
          MemLp (F (σ k) r) 2 (volume.restrict (ball (0:Plane) R)) ∧
          l2dist (ball 0 R) (F (σ k) r) (V r) < ε := by
  let q := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hq (n : ℕ) : 0 < q n := by unfold q; positivity
  have hex (n : ℕ) : ∃ m : ℕ, n ≤ m ∧
      ∀ r ∈ Icc (q n) (n:ℝ), energySpace univ (F m r) ∧
        l2dist (ball 0 (n:ℝ)) (F m r) (V r) < q n :=
    (((eventually_ge_atTop n).filter_mono hu).and
      (uniform_slice_limit hb hu hl (hq n) n n (hq n))).exists
  choose j hj using hex
  obtain ⟨φ,hφ,hσ⟩ := strictMono_subseq_of_id_le (fun n => (hj n).1)
  refine ⟨j ∘ φ,hσ,?_⟩
  intro s hs t _ R _ ε he
  have hlq : Tendsto (fun k => q (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlarge : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  filter_upwards [hlq.eventually (gt_mem_nhds hs),hlq.eventually (gt_mem_nhds he),
    hlarge.eventually (eventually_ge_atTop R), hlarge.eventually (eventually_ge_atTop t)]
    with k hk he' hR ht
  intro r hr
  obtain ⟨hf,hd⟩ := (hj (φ k)).2 r ⟨hk.le.trans hr.1,hr.2.trans ht⟩
  have hv := (hl r (hs.trans_le hr.1)).1.1
  exact ⟨finite_restrict hf _,(l2dist_mono hf hv (ball_subset_ball hR)).trans_lt (hd.trans he')⟩

/-- Compactness in space alone and an eventual time modulus give the
positive-time spacetime compactness needed for Proposition 5.1. -/
theorem extract_limit {Ω : Region} {v : PathField} {T : ℕ → ℝ} {z : ℕ → Plane}
    (hr : SpatialRellich)
    (hb : Controlled (fun k => rescaled Ω v (T k) (z k)) C) :
    ∃ (σ : ℕ → ℕ) (V : PathField), StrictMono σ ∧
      LocalLimit Ω v (T ∘ σ) (z ∘ σ) V := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : U.toFilter ≤ atTop := Ultrafilter.of_le _
  obtain ⟨V,hV⟩ := choose_slices hr hb hu
  obtain ⟨σ,hσ,h⟩ := diagonal_slices hb hu hV
  refine ⟨σ,V,hσ,fun t ht => (hV t ht).1.1,fun t ht => (hV t ht).1.2.1,
    fun t ht => (slice_continuous hb hu hV ht).continuousWithinAt,?_,h⟩
  have hC := hb.positive
  refine ⟨C+C,by positivity,?_⟩
  intro t ht
  obtain ⟨_,_,hv,hg⟩ := (hV t ht).1
  apply add_le_add hv
  rw [mul_comm]
  exact (le_div_iff₀ (Real.sqrt_pos.2 ht)).mp hg

end ExteriorFlow
