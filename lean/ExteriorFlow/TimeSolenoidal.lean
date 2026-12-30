-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.OrbitDerivative

/-! # The time derivative belongs to the solenoidal energy space -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem gradient_rep {Ω : Region} {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    ∃ g : Lp Plane 2 (volume.restrict Ω), ∀ u, MemLp u 2 (volume.restrict Ω) →
      inner ℝ (inL2 Ω u) g = ∫ x in Ω, ∑ i, u x i * partialAt i φ x := by
  let G : Field := fun x => WithLp.toLp 2 (fun i => partialAt i φ x)
  have hc : Continuous G := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi (f := fun x : Plane => fun i => partialAt i φ x) ?_)
    intro i
    exact (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk : HasCompactSupport G := by
    have hb : HasCompactSupport (fderiv ℝ φ) := by
      apply HasCompactSupport.fderiv
      exact hφ.2.1
    apply IsCompact.of_isClosed_subset hb isClosed_closure
    apply closure_mono
    intro x hx he
    apply hx
    ext i
    simp [G,partialAt,show fderiv ℝ φ x = 0 from he]
  have hm : MemLp G 2 (volume.restrict Ω) := hc.memLp_of_hasCompactSupport hk
  refine ⟨inL2 Ω G,fun u hu => ?_⟩
  rw [test_l2_class hu hm]
  apply integral_congr_ae
  filter_upwards with x
  simp [PiLp.inner_apply,G,mul_comm]

theorem StrongRegularity.solenoidal_derivative {Ω : Region} {v a : PathField}
    (h : StrongRegularity Ω v a) {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    ∃ w : ℝ → Lp Plane 2 (volume.restrict Ω),
      MemLp w 2 (volume.restrict (Icc s t)) ∧
      (∀ l ∈ Icc s t, ∀ r ∈ Icc s t, inL2 Ω (v r) - inL2 Ω (v l) = ∫ x in l..r, w x) ∧
      ∀ᵐ r ∂volume.restrict (Ioo s t), energySpace Ω (w r) ∧
        HasDerivAt (fun l => inL2 Ω (v l)) (w r) r := by
  obtain ⟨_,_,w,hw,hp⟩ := h.2.2 s hs t ht
  refine ⟨w,hw,hp,?_⟩
  have hi : IntervalIntegrable w volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (hw.integrable (by norm_num)).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hi.ae_hasDerivAt_integral]
    with r hr hd
  rw [uIcc_of_le ht.le] at hd
  have hrc := Ioo_subset_Icc_self hr
  have hn : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hv : HasDerivAt (fun l => inL2 Ω (v l)) (w r) r := by
    refine ((hd hrc r hrc).const_add (inL2 Ω (v r))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with l hl
    exact sub_eq_iff_eq_add'.mp (hp r hrc l hl)
  have hm := Lp.memLp (w r)
  refine ⟨⟨hm,?_⟩,hv⟩
  intro φ hφ
  obtain ⟨g,hg⟩ := gradient_rep (Ω := Ω) hφ
  have he : (fun l => inner ℝ (inL2 Ω (v l)) g) =ᶠ[𝓝 r] fun _ => (0:ℝ) := by
    filter_upwards [hn] with l hl
    have hl' := (h.1 l (hs.trans_le hl.1)).1
    exact (hg _ hl'.1).trans (hl'.2 φ hφ)
  have hd' := (hv.inner ℝ (hasDerivAt_const r g)).congr_of_eventuallyEq he.symm
  have heq := hd'.unique (hasDerivAt_const r (0:ℝ))
  rw [← hg _ hm]
  have hw' : inL2 Ω (w r) = w r := by
    unfold inL2
    rw [dite_eq_left hm]
    exact Lp.ext hm.coeFn_toLp
  rw [hw']
  simpa using heq

end ExteriorFlow
