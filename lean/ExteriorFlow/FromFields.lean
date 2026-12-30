-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Bounds

/-! # Derive energy profiles from the weak solution -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem size_eq_norm_inL2 {E : Type} [NormedAddCommGroup E]
    {Ω : Region} {f : Plane → E} (hf : MemLp f 2 (volume.restrict Ω)) :
    size Ω 2 f = ‖inL2 Ω f‖ := by
  classical
  unfold size inL2
  rw [dite_eq_left hf, Lp.norm_toLp]
  norm_num [lpNorm]

private theorem intervalIntegrable_size_sq {E : Type} [NormedAddCommGroup E]
    {Ω : Region} {f : ℝ → Plane → E} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hm : MemLp (fun r => inL2 Ω (f r)) 2 (volume.restrict (Icc s t)))
    (hf : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      MemLp (f r) 2 (volume.restrict Ω)) :
    IntervalIntegrable (fun r => size Ω 2 (f r) ^ 2) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hi : IntegrableOn (fun r => ‖inL2 Ω (f r)‖ ^ 2) (Icc s t) volume :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hsub : Ioc s t ⊆ Ioi (0 : ℝ) := by
    intro r hr
    exact lt_of_le_of_lt hs hr.1
  have ha : ∀ᵐ r ∂volume.restrict (Ioc s t),
      MemLp (f r) 2 (volume.restrict Ω) :=
    hf.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  refine Integrable.congr (hi.mono_set Ioc_subset_Icc_self) ?_
  filter_upwards [ha] with r hr
  rw [size_eq_norm_inL2 hr]

theorem solution_profiles {Ω : Region} {χ : Plane → ℝ} {α : ℝ}
    {v₀ : Field} {v : PathField} (hs : Solution Ω χ α v₀ v) :
    Profiles (energy Ω v) (enstrophy Ω v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact sq_nonneg _
  · intro t ht
    exact sq_nonneg _
  · refine (hs.continuous.norm.mul hs.continuous.norm).congr ?_
    intro t ht
    simp only [energy, size_eq_norm_inL2 (hs.finite t ht).1, pow_two, Pi.mul_apply]
  · intro t ht
    rcases lt_or_eq_of_le ht with h | h
    · refine intervalIntegrable_size_sq (Ω := Ω) (f := fun r => grad Ω (v r))
        le_rfl ht (hs.gradient t h) ?_
      filter_upwards [hs.noSlip] with r hr
      exact (grad_of_exists hr.1.2.1).1
    · subst t
      simp [IntervalIntegrable]

theorem stokes_time_integral {Ω : Region} {v a : PathField}
    (hs : StrongRegularity Ω v a) {s t : ℝ} (hs₀ : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => size Ω 2 (a r) ^ 2) volume s t := by
  rcases lt_or_eq_of_le hst with h | h
  · refine intervalIntegrable_size_sq (Ω := Ω) (f := a)
      hs₀.le hst (hs.2.2 s hs₀ t h).2.1 ?_
    filter_upwards [hs.2.1] with r hr
    exact hr.2.1.1
  · subst t
    simp [IntervalIntegrable]

end ExteriorFlow
