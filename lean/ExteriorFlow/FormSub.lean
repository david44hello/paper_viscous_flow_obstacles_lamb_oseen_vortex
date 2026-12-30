-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip

/-! # Difference of two no-slip fields -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem memLp_linear_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Plane} {f : Plane → E} (hf : MemLp f 2 μ) (L : E →L[ℝ] ℝ) :
    MemLp (fun x => L (f x)) 2 μ := by
  exact (hf.norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => L.le_opNorm (f x))

private theorem integrable_div_test {Ω : Region} {u : Field} {φ : Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hφ : scalarTest univ φ) :
    Integrable (fun x => ∑ i, u x i * partialAt i φ x) (volume.restrict Ω) := by
  have hc : Continuous (fderiv ℝ φ) :=
    hφ.1.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ φ) := by
    exact hφ.2.1.fderiv ℝ
  have hd : MemLp (fderiv ℝ φ) 2 (volume.restrict Ω) :=
    hc.memLp_of_hasCompactSupport hs
  have hi (i : Fin 2) :
      Integrable (fun x => u x i * partialAt i φ x) (volume.restrict Ω) := by
    have hu' : MemLp (fun x => u x i) 2 (volume.restrict Ω) :=
      memLp_linear_apply hu (EuclideanSpace.proj i)
    have hd' : MemLp (partialAt i φ) 2 (volume.restrict Ω) :=
      memLp_linear_apply hd (ContinuousLinearMap.apply ℝ ℝ (basis i))
    exact hu'.integrable_mul hd'
  simp only [Fin.sum_univ_two]
  exact (hi 0).add (hi 1)

theorem energy_space_sub {Ω : Region} {u w : Field} (hu : energySpace Ω u) (hw : energySpace Ω w) :
    energySpace Ω (u-w) := by
  refine ⟨hu.1.sub hw.1, ?_⟩
  intro φ hφ
  have hsub (x : Plane) (i : Fin 2) : (u - w) x i = u x i - w x i := rfl
  simp only [hsub, sub_mul, Finset.sum_sub_distrib]
  rw [integral_sub (integrable_div_test hu.1 hφ) (integrable_div_test hw.1 hφ),
    hu.2 φ hφ, hw.2 φ hφ, sub_zero]

private theorem memLp_zero_extension {E : Type} [NormedAddCommGroup E]
    {Ω : Region} (ho : IsOpen Ω) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (Ω.indicator f) 2 (volume.restrict (univ : Region)) := by
  rw [Measure.restrict_univ]
  exact (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 hf

theorem form_space_sub {Ω : Region} (ho : IsOpen Ω) {u w : Field}
    (hu : formSpace Ω u) (hw : formSpace Ω w) :
    formSpace Ω (u-w) ∧ grad Ω (u-w) =ᵐ[volume.restrict Ω] grad Ω u - grad Ω w := by
  have hd : weakJac Ω (u - w) (grad Ω u - grad Ω w) :=
    weakJac_sub hu.1.1 hw.1.1 (grad_of_exists hu.2.1) (grad_of_exists hw.2.1)
  have hex : ∃ G, weakJac Ω (u - w) G := ⟨_, hd⟩
  have hg := grad_of_exists hex
  have heq : grad Ω (u - w) =ᵐ[volume.restrict Ω] grad Ω u - grad Ω w :=
    weakJac_unique ho hg hd
  refine ⟨⟨energy_space_sub hu.1 hw.1, hex, ?_⟩, heq⟩
  have hz := weakJac_sub (memLp_zero_extension ho hu.1.1)
    (memLp_zero_extension ho hw.1.1) hu.2.2 hw.2.2
  have hfield : Ω.indicator (u - w) = Ω.indicator u - Ω.indicator w := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have hpoint : ∀ᵐ x ∂(volume : Measure Plane),
      x ∈ Ω → grad Ω (u - w) x = (grad Ω u - grad Ω w) x :=
    (ae_restrict_iff' ho.measurableSet).mp heq
  have hind : Ω.indicator (grad Ω u) - Ω.indicator (grad Ω w)
      =ᵐ[volume.restrict (univ : Region)] Ω.indicator (grad Ω (u - w)) := by
    rw [Measure.restrict_univ]
    filter_upwards [hpoint] with x hx
    by_cases h : x ∈ Ω
    · simp only [Pi.sub_apply, Set.indicator_of_mem h]
      exact (hx h).symm
    · simp [h]
  rw [hfield]
  refine ⟨memLp_zero_extension ho hg.1, ?_⟩
  intro φ hφ i j
  rw [hz.2 φ hφ i j]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hind] with x hx
  exact congrArg (fun A : Matrix2 => A (i,j) * φ x) hx

end ExteriorFlow
