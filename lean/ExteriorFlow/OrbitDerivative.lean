-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Stokes
public import ExteriorFlow.Pairing

/-! # Symmetry of the Stokes evolution and differentiation on the operator domain -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {S : ℝ → Field → Field} {u a f g : Field}

theorem test_l2_class (hu : MemLp u 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) :
    inner ℝ (inL2 Ω u) (inL2 Ω f) = dotIntegral Ω u f := by
  rw [dotIntegral_eq_inner hu hf]
  unfold inL2
  rw [dite_eq_left hu, dite_eq_left hf]

private theorem symmetric_graph (hu : stokesGraph Ω u a) (hf : stokesGraph Ω f g) :
    inner ℝ (inL2 Ω a) (inL2 Ω f) = inner ℝ (inL2 Ω u) (inL2 Ω g) := by
  rw [test_l2_class hu.2.1.1 hf.1.1.1, real_inner_comm (inL2 Ω g),
    test_l2_class hf.2.1.1 hu.1.1.1, hu.2.2 _ hf.1, hf.2.2 _ hu.1]
  exact integral_congr_ae (Eventually.of_forall (fun _ => real_inner_comm _ _))

theorem orbit_initial (h : StokesEvolution Ω S) (hf : energySpace Ω f) :
    inL2 Ω (S 0 f) = inL2 Ω f := by
  unfold inL2
  rw [dite_eq_left (h.finite _ hf 0 le_rfl).1,dite_eq_left hf.1]
  exact MemLp.toLp_congr _ _ (h.initial _ hf)

private theorem backward_constant (h : StokesEvolution Ω S)
    (hu : energySpace Ω u) (hf : energySpace Ω f) {t r : ℝ} (hr : r ∈ Ioo 0 t) :
    HasDerivAt (fun s => inner ℝ (inL2 Ω (S s u)) (inL2 Ω (S (t-s) f))) 0 r := by
  obtain ⟨a,ha,hd⟩ := h.generator _ hu r hr.1
  obtain ⟨b,hb,hb'⟩ := h.generator _ hf _ (sub_pos.mpr hr.2)
  have ht := hb'.scomp r ((hasDerivAt_id' r).const_sub t)
  have ht' : HasDerivAt (fun s => inL2 Ω (S (t-s) f)) (inL2 Ω b) r := by
    simpa [Function.comp_def] using ht
  simpa only [inner_neg_left,← symmetric_graph ha hb, add_neg_cancel] using hd.inner ℝ ht'

theorem orbit_symmetric (h : StokesEvolution Ω S)
    (hu : energySpace Ω u) (hf : energySpace Ω f) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ (inL2 Ω (S t u)) (inL2 Ω f) = inner ℝ (inL2 Ω u) (inL2 Ω (S t f)) := by
  have h₁ := (h.continuous _ hu).mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  have h₂ : ContinuousOn (fun s => inL2 Ω (S (t-s) f)) (Icc 0 t) :=
    (h.continuous _ hf).comp (continuousOn_const.sub continuousOn_id)
      (fun s hs => sub_nonneg.mpr hs.2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (h₁.inner h₂) (fun _ hr => backward_constant h hu hf hr)
    (intervalIntegrable_const (c := (0:ℝ)))
  simpa only [sub_self,sub_zero,orbit_initial h hf,orbit_initial h hu,
    intervalIntegral.integral_zero,eq_comm (a := (0:ℝ)),sub_eq_zero] using he

private theorem image_pair (h : StokesEvolution Ω S) (hu : stokesGraph Ω u a)
    (hf : energySpace Ω f) {t : ℝ} (ht : 0 < t)
    (hd : HasDerivAt (fun r => inL2 Ω (S r u)) (-(inL2 Ω g)) t) :
    inner ℝ (inL2 Ω g) (inL2 Ω f) = inner ℝ (inL2 Ω (S t a)) (inL2 Ω f) := by
  obtain ⟨b,hb,hb'⟩ := h.generator _ hf _ ht
  have he : (fun r => inner ℝ (inL2 Ω u) (inL2 Ω (S r f))) =ᶠ[𝓝 t]
      (fun r => inner ℝ (inL2 Ω (S r u)) (inL2 Ω f)) := by
    filter_upwards [Ici_mem_nhds ht] with r hr
    exact (orbit_symmetric h hu.1.1 hf hr).symm
  have hw := ((hasDerivAt_const t (inL2 Ω u)).inner ℝ hb').congr_of_eventuallyEq he.symm
  have heq := (hd.inner ℝ (hasDerivAt_const t (inL2 Ω f))).unique hw
  rw [orbit_symmetric h hu.2.1 hf ht.le,symmetric_graph hu hb]
  simpa using heq

theorem orbit_graph_derivative (h : StokesEvolution Ω S) (hu : stokesGraph Ω u a)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => inL2 Ω (S r u)) (-(inL2 Ω (S t a))) t := by
  obtain ⟨g,hg,hd⟩ := h.generator _ hu.1.1 t ht
  have eqn (f : Field) (hf : energySpace Ω f) := image_pair h hu hf ht hd
  have he : inL2 Ω g = inL2 Ω (S t a) := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_right,inner_sub_left,inner_sub_left,eqn _ hg.2.1,
      eqn _ (h.finite _ hu.2.1 t ht.le),sub_self,sub_self,sub_self]
  rwa [← he]

end ExteriorFlow
