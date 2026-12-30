-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Pairing
public import ExteriorFlow.Limits

/-! # Rellich compactness on individual time slices -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open Metric

def l2dist (Ω : Region) (u v : Field) : ℝ := size Ω 2 (u-v)

theorem l2dist_eq {Ω : Region} {u v : Field} (hu : MemLp u 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω)) :
    l2dist Ω u v = dist (inL2 Ω u) (inL2 Ω v) := by
  classical
  rw [dist_eq_norm, inL2, inL2, dite_eq_left hu, dite_eq_left hv,
    l2dist, ← norm_toLp_eq_size (hu.sub hv),MemLp.toLp_sub]

theorem finite_restrict {u : Field} (hu : energySpace univ u) (Ω : Region) :
    MemLp u 2 (volume.restrict Ω) := by
  have h := hu.1
  rw [Measure.restrict_univ] at h
  exact h.mono_measure Measure.restrict_le_self

theorem l2dist_mono {u v : Field} (hu : energySpace univ u) (hv : energySpace univ v)
    {Ω Ω' : Region} (h : Ω ⊆ Ω') : l2dist Ω u v ≤ l2dist Ω' u v := by
  have hf := (finite_restrict hu Ω').sub (finite_restrict hv Ω')
  unfold l2dist size
  rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl))

theorem sample_extraction {F : ℕ → Field} {U : Ultrafilter ℕ} {N D : ℝ}
    (hr : SpatialRellich) (hn : 0 < N) (hd : 0 < D)
    (hb : ∀ᶠ k in U.toFilter, SpatialBounds (F k) N D) :
    ∃ u : Field, SpatialBounds u N D ∧ ∀ R : ℝ,
      Tendsto (fun k => restrictField R (F k)) U.toFilter (𝓝 (restrictField R u)) := by
  let g := fun k => samples (F k)
  obtain ⟨p,⟨u,hu,rfl⟩,ht⟩ :=
    (hr N D hn hd).ultrafilter_le_nhds' (U.map g)
      (show ∀ᶠ k in U.toFilter, g k ∈ samples '' {w | SpatialBounds w N D} from
        hb.mono (fun k h => ⟨F k,h,rfl⟩))
  have hh : Tendsto g U.toFilter (𝓝 (samples u)) := ht
  exact ⟨u,hu,tendsto_pi_nhds.mp hh⟩

theorem l2dist_of_balls {u v : Field} (hu : energySpace univ u)
    (hv : energySpace univ v) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ R : ℝ, l2dist (ball 0 R) u v ≤ ε) : l2dist univ u v ≤ ε := by
  have h₂ := hu.1.sub hv.1
  rw [Measure.restrict_univ] at h₂
  have hi := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  have ht := tendsto_setIntegral_of_monotone (s := fun n : ℕ => ball (0:Plane) (n:ℝ))
    (fun _ => measurableSet_ball) (fun _ _ h => ball_subset_ball (by exact_mod_cast h))
    (hi.integrableOn)
  rw [iUnion_ball_nat] at ht
  have hsq : ∀ Ω : Region, (∫ x in Ω, ‖(u-v) x‖^2) = l2dist Ω u v ^ 2 := by
    intro Ω
    have hf := h₂.mono_measure (Measure.restrict_le_self (s := Ω))
    have hh := dotIntegral_eq_inner hf hf
    rw [real_inner_self_eq_norm_sq,norm_toLp_eq_size hf] at hh
    simpa only [l2dist,dotIntegral,real_inner_self_eq_norm_sq] using hh
  have hend : (∫ x in (univ : Region), ‖(u-v) x‖^2) ≤ ε^2 := by
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    rw [hsq]
    exact pow_le_pow_left₀ (size_nonneg _ _ _) (h _) _
  rw [hsq] at hend
  exact le_of_sq_le_sq hend he

end ExteriorFlow
