-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.PerturbationData
public import ExteriorFlow.TestStress
public import ExteriorFlow.Majorants
public import ExteriorFlow.Elementary
public import ExteriorFlow.Projection

/-! # From the tested convective equation at positive times to the interval identity at zero -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ φ : Field} {v : PathField}

private theorem norm_class {E : Type} [NormedAddCommGroup E] {u : Plane → E}
    (hu : MemLp u 2 (volume.restrict Ω)) : ‖inL2 Ω u‖ = size Ω 2 u := by
  unfold inL2
  rw [dite_eq_left hu, norm_toLp_eq_size]

private theorem tested_profiles (h : ConvectiveData Ω χ α v₀ v) :
    Profiles (energy Ω v) (enstrophy Ω v) := by
  refine ⟨fun _ _ => sq_nonneg _,fun _ _ => sq_nonneg _,?_,?_⟩
  · refine (h.continuous.norm.pow 2).congr ?_
    intro t ht
    exact (congrArg (fun x : ℝ => x^2) (norm_class (h.finite t ht).1)).symm
  · intro t ht
    rcases ht.eq_or_lt with he|hh
    · subst t
      exact IntervalIntegrable.refl
    · exact h.dissipation t hh

private theorem tested_gradient (h : ConvectiveData Ω χ α v₀ v) (T : ℝ) (hT : 0 < T) :
    MemLp (fun t => inL2 Ω (grad Ω (v t))) 2 (volume.restrict (Icc 0 T)) := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hm : AEStronglyMeasurable (fun t => inL2 Ω (grad Ω (v t))) (volume.restrict (Ioc 0 T)) :=
    (h.form.2.mono (show Ioc 0 T ⊆ Ioi 0 from fun _ hr => hr.1)).aestronglyMeasurable
      measurableSet_Ioc
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (h.dissipation _ hT)
  refine Integrable.congr hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [enstrophy,norm_class (grad_of_exists (h.form.1 r hr.1).2.1).1]

private theorem tested_continuous (h : ConvectiveData Ω χ α v₀ v) (hφ : formSpace Ω φ) :
    ContinuousOn (fun t => dotIntegral Ω (v t) φ) (Ici 0) := by
  have hc : ContinuousOn (fun t => inner ℝ (inL2 Ω (v t)) (inL2 Ω φ)) (Ici 0) :=
    h.continuous.inner continuousOn_const
  refine hc.congr ?_
  intro r hr
  dsimp only
  rw [dotIntegral_eq_inner (h.finite r hr).1 hφ.1.1]
  simp only [inL2,dite_eq_left (h.finite r hr).1,dite_eq_left hφ.1.1]

private theorem tested_bound (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hp : TransportByParts Ω) (hl : Ladyzhenskaya Ω)
    (h : ConvectiveData Ω χ α v₀ v) (hφ : test Ω φ) {r : ℝ} (hr : 0 < r) :
    |testedEvolution Ω χ α v φ r| ≤
      (forcingSize Ω χ α v A r + size Ω 2 (grad Ω (v r))) * size Ω 2 (grad Ω φ) := by
  obtain ⟨hx,hjac⟩ := test_formSpace ho hφ
  have hv := h.form.1 r hr
  have hJ := (grad_of_exists hx.2.1).1
  have hF := (flux_four (v := v) (t := r) α (hl.choose_spec.2 _ hv).1
    (ha.local_fourth r hr.le).1).1
  have hforce : dotIntegral Ω (vortexForce χ α r) φ = α * dotIntegral Ω (remainder χ r) φ := by
    simp only [vortexForce, dotIntegral, Pi.smul_apply, real_inner_smul_left, integral_const_mul]
  rw [testedEvolution,← force_identity ho hχ ha hb hp hl hr hv hφ,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (pairing_bound (grad_of_exists hv.2.1).1 hJ))
  rw [forcePair,← form_ae_right _ hjac,hforce]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (pairing_bound hF hJ)
    (mul_le_mul_of_nonneg_left (ha.remainder_dual r hr.le φ hx) (abs_nonneg α))).trans_eq ?_
  unfold forcingSize
  ring

private theorem tested_integrable (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hp : TransportByParts Ω) (hl : Ladyzhenskaya Ω)
    (h : ConvectiveData Ω χ α v₀ v) (hφ : test Ω φ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (testedEvolution Ω χ α v φ) volume 0 T := by
  obtain ⟨K,_,_,hmajor⟩ := stress_majorant ha h.form.1 hl α v₀
  have pr := tested_profiles h
  have he := (envelope_integral (K := K) hT (stress_integrable pr T hT)).1
  have hc : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 T := intervalIntegrable_const
  have hi := ((he.add (hc.add (pr.locally_integrable T hT))).mul_const (size Ω 2 (grad Ω φ)))
  refine hi.mono_fun' ?_ ?_
  · refine (stronglyMeasurable_deriv (fun r => dotIntegral Ω (v r) φ)).aestronglyMeasurable.congr ?_
    rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (h.equation φ hφ r hr.1).deriv
  · rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    refine (tested_bound ho hχ ha hb hp hl h hφ hr.1).trans ?_
    apply mul_le_mul_of_nonneg_right _ (size_nonneg _ _ _)
    refine add_le_add (hmajor r hr.1) ?_
    change size Ω 2 (grad Ω (v r)) ≤ 1 + size Ω 2 (grad Ω (v r)) ^ 2
    nlinarith [sq_nonneg (size Ω 2 (grad Ω (v r)) - 1 / 2)]

theorem tested_to_interval (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hp : TransportByParts Ω) (hl : Ladyzhenskaya Ω) (h : ConvectiveData Ω χ α v₀ v) :
    PerturbationData Ω χ α v₀ v := by
  refine ⟨h.initial,h.finite,h.continuous,h.form,tested_gradient h,?_⟩
  intro φ hφ s hs t ht
  obtain ⟨hx,hjac⟩ := test_formSpace ho hφ
  let rhs := fun r => dotIntegral Ω (flux χ α v r) (jac φ) -
    dotIntegral Ω (grad Ω (v r)) (jac φ) + dotIntegral Ω (vortexForce χ α r) φ
  have heq (r : ℝ) (hr : 0 < r) : testedEvolution Ω χ α v φ r = rhs r := by
    rw [testedEvolution,← force_identity ho hχ ha hb hp hl hr (h.form.1 r hr) hφ,
      form_ae_right _ hjac, forcePair]
    unfold rhs
    ring
  have hi : IntervalIntegrable rhs volume s t := by
    have hsub : uIcc s t ⊆ uIcc 0 t := by
      rw [uIcc_of_le ht,uIcc_of_le (hs.trans ht)]
      exact Icc_subset_Icc hs le_rfl
    refine ((tested_integrable ho hχ ha hb hp hl h hφ (hs.trans ht)).mono_set hsub).congr_ae ?_
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact heq r (hs.trans_lt hr.1)
  refine ⟨hi,(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((tested_continuous h hx).mono (fun _ hr => hs.trans hr.1)) ?_ hi).symm⟩
  intro r hr
  have hpos := hs.trans_lt hr.1
  rw [← heq r hpos]
  exact h.equation _ hφ _ hpos

theorem energy_existence_of_convective (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hp : TransportByParts Ω) (hl : Ladyzhenskaya Ω) (he : ConvectiveExistence Ω χ α) :
    GMExistence Ω χ α := by
  apply energy_existence_of_perturbation ho hχ ha hb hl
  intro f hf
  exact (he _ hf).imp fun _ h => tested_to_interval ho hχ ha hb hp hl h

end ExteriorFlow
