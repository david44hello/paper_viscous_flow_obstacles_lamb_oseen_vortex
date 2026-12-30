-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FormSub
public import ExteriorFlow.CompactJac

/-! # A compact solenoidal test is in the zero-trace form space -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma testForm_zero_off {φ : Field} {x : Plane}
    (hx : x ∉ tsupport φ) : φ x = 0 := by
  by_contra h
  exact hx (subset_closure (show x ∈ Function.support φ from h))

private lemma testForm_jac_zero_off {φ : Field} {x : Plane}
    (hx : x ∉ tsupport φ) : jac φ x = 0 := by
  have hc : IsClosed (tsupport φ) := isClosed_closure
  have hn : (tsupport φ)ᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds hx
  have he : φ =ᶠ[𝓝 x] (fun _ : Plane => (0 : Plane)) := by
    filter_upwards [hn] with y hy
    exact testForm_zero_off hy
  have hd : fderiv ℝ φ x = 0 := by
    rw [he.fderiv_eq]
    simp
  unfold jac
  rw [hd]; rfl

private lemma testForm_solenoidal {Ω : Region} (ho : IsOpen Ω)
    {φ : Field} (hφ : test Ω φ) : solenoidal Ω φ := by
  intro ψ hψ
  have hc := fun i : Fin 2 => smooth_component_test hφ.1 hψ i i
  have hind :
      Ω.indicator (fun x => ∑ i, φ x i * partialAt i ψ x) =
        (fun x => ∑ i, φ x i * partialAt i ψ x) := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx _
    · have hx' : x ∉ tsupport φ := fun h => hx (hφ.2.2.1 h)
      rw [Set.indicator_of_notMem hx]
      simp [testForm_zero_off hx']
  have hz :
      (fun x => jac φ x (0,0) * ψ x + jac φ x (1,1) * ψ x) =
        (fun _ : Plane => (0 : ℝ)) := by
    funext x
    have ht := hφ.2.2.2 x
    rw [Fin.sum_univ_two] at ht
    rw [← add_mul, ht, zero_mul]
  have hsum :
      (∫ x, jac φ x (0,0) * ψ x) + (∫ x, jac φ x (1,1) * ψ x) = 0 := by
    rw [← integral_add (hc 0).1 (hc 1).1, hz, integral_zero]
  rw [← integral_indicator ho.measurableSet, hind]
  simp only [Fin.sum_univ_two]
  rw [integral_add (hc 0).2.1 (hc 1).2.1, (hc 0).2.2, (hc 1).2.2]
  linarith only [hsum]

private lemma testForm_grad_extension {Ω : Region} (ho : IsOpen Ω)
    {φ : Field} (hφ : test Ω φ)
    (hg : grad Ω φ =ᵐ[volume.restrict Ω] jac φ) :
    Ω.indicator (grad Ω φ) =ᵐ[volume.restrict (univ : Region)] jac φ := by
  rw [Measure.restrict_univ]
  have ha : ∀ᵐ x ∂(volume : Measure Plane),
      x ∈ Ω → grad Ω φ x = jac φ x :=
    (ae_restrict_iff' ho.measurableSet).mp hg
  filter_upwards [ha] with x hx
  by_cases hm : x ∈ Ω
  · rw [Set.indicator_of_mem hm, hx hm]
  · have hx' : x ∉ tsupport φ := fun h => hm (hφ.2.2.1 h)
    rw [Set.indicator_of_notMem hm, testForm_jac_zero_off hx']

theorem test_formSpace {Ω : Region} (ho : IsOpen Ω) {φ : Field} (hφ : test Ω φ) :
    formSpace Ω φ ∧ grad Ω φ =ᵐ[volume.restrict Ω] jac φ := by
  have hm : MemLp φ 2 (volume.restrict Ω) := by
    apply hφ.1.continuous.memLp_of_hasCompactSupport
    exact hφ.2.1
  have hw : weakJac Ω φ (jac φ) := compact_weakJac hφ.1 hφ.2.1
  have hex : ∃ G, weakJac Ω φ G := ⟨jac φ, hw⟩
  have hg : grad Ω φ =ᵐ[volume.restrict Ω] jac φ :=
    weakJac_unique ho (grad_of_exists hex) hw
  have hu : weakJac univ φ (jac φ) := compact_weakJac hφ.1 hφ.2.1
  have hind : Ω.indicator φ = φ := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx _
    · have hx' : x ∉ tsupport φ := fun h => hx (hφ.2.2.1 h)
      rw [Set.indicator_of_notMem hx, testForm_zero_off hx']
  have he := testForm_grad_extension ho hφ hg
  refine ⟨⟨⟨hm, testForm_solenoidal ho hφ⟩, hex, ?_⟩, hg⟩
  rw [hind]
  refine ⟨(memLp_congr_ae he).mpr hu.1, ?_⟩
  intro ψ hψ i j
  rw [hu.2 ψ hψ i j]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end ExteriorFlow
