-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.PuncturedEquation
public import ExteriorFlow.PlaneTheory
public import ExteriorFlow.PlaneDivergence
public import ExteriorFlow.PlaneSolSum
public import ExteriorFlow.OseenGradient

/-! # Bounds for the stress of the limiting field on each positive time interval -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {v V : PathField} {T : ℕ → ℝ} {z : ℕ → Plane} {β : ℝ}

private theorem planar_form (h : LocalLimit Ω v T z V) {r : ℝ} (hr : 0 < r) :
    formSpace univ (V r) := by
  refine ⟨h.finite _ hr,h.gradient _ hr,?_⟩
  simpa using (grad_of_exists (h.gradient _ hr))

private theorem planar_gradient (h : LocalLimit Ω v T z V) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    weakJac univ (planeVelocity β V r) (β • jac (oseen r) + grad univ (V r)) := by
  have hs := smooth_oseen r hr
  have hi : MemLp (jac (β • oseen r)) 2 (volume.restrict univ) := by
    rw [Measure.restrict_univ,jac_smul hs]
    exact (oseen_gradient hr).const_smul β
  have hw := smooth_sum_weakJac (f := β • oseen r) (h.finite _ hr).1 (h.gradient _ hr)
    (hs.const_smul β) hi
  rw [jac_smul hs] at hw
  exact hw

private theorem planar_fourth (h : LocalLimit Ω v T z V) (hl : Ladyzhenskaya univ)
    (β : ℝ) {r : ℝ} (hr : 0 < r) :
    MemLp (planeVelocity β V r) 4 (volume.restrict univ) := by
  obtain ⟨_,_,hL⟩ := hl
  have hu := (hL _ (planar_form h hr)).1
  have ho : MemLp (oseen r) 4 (volume.restrict univ) := by
    simpa using (oseen_power (by norm_num : (2:ℝ) < 4)).finite hr
  exact (ho.const_smul β).add hu

private theorem limit_energy_uniform (h : LocalLimit Ω v T z V) (hl : Ladyzhenskaya univ)
    {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ≥ s,
      size univ 4 (V r) ≤ K ∧ size univ 2 (grad univ (V r)) ≤ K := by
  obtain ⟨M,hM,hb⟩ := h.bounded
  obtain ⟨B,hB,hL⟩ := hl
  let G := M / Real.sqrt s
  have hg : 0 < G := by unfold G; positivity
  refine ⟨max G (Real.sqrt (B*M*G)),hg.trans_le (le_max_left _ _),?_⟩
  intro r hr
  have ht := hs.trans_le hr
  have hn := (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
    (size_nonneg _ _ _))).trans (hb _ ht)
  have hd : size univ 2 (grad univ (V r)) ≤ G := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hs)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr) (size_nonneg _ _ _)).trans
      ((le_add_of_nonneg_left (size_nonneg _ _ _)).trans (hb _ ht))
  refine ⟨le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right _ _),hd.trans (le_max_left _ _)⟩
  exact (hL _ (planar_form h ht)).2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hn hB.le) hd (size_nonneg _ _ _) (by positivity))

private theorem limit_stress_size {u : Field} (hu : MemLp u 4 (volume.restrict univ))
    {G : Plane → Matrix2} (hg : weakJac univ u G) :
    size univ 2 (quadratic u - grad univ u) ≤ size univ 4 u ^ 2 + size univ 2 G := by
  have he := weakJac_unique isOpen_univ (grad_of_exists ⟨_,hg⟩) hg
  rw [sub_eq_add_neg]
  refine (add_size_two (mixed_mem hu hu)).trans (add_le_add (quadratic_norm hu) ?_)
  unfold size
  rw [lpNorm_neg,← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]

private theorem total_stress_bound (h : LocalLimit Ω v T z V)
    (hl : Ladyzhenskaya univ) (β : ℝ)
    (hjac : ∀ s > 0, ∃ L > 0, ∀ t ≥ s, size univ 2 (jac (oseen t)) ≤ L)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ s, size univ 2 (nsTensor univ (planeVelocity β V) r) ≤ C := by
  obtain ⟨K,hK,hV⟩ := limit_energy_uniform h hl hs
  obtain ⟨A,hA,hθ⟩ := oseen_power (by norm_num : (2:ℝ) < 4)
  obtain ⟨L,hL,hJ⟩ := hjac _ hs
  let M := A*s^((1:ℝ)/4-1/2)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨(|β| * M+K)^2 + (|β| * L+K),by positivity,?_⟩
  intro r hr
  have ht := hs.trans_le hr
  obtain ⟨hf,hg⟩ := hV _ hr
  obtain ⟨ho,ho'⟩ := hθ _ ht
  have ho₄ : MemLp (oseen r) 4 (volume.restrict univ) := by simpa using ho
  have hθ₄ : size univ 4 (oseen r) ≤ M := by
    rw [size,Measure.restrict_univ]
    exact ho'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs hr (by norm_num)) hA.le)
  have hu : size univ 4 (planeVelocity β V r) ≤ |β| * M+K := by
    have hh : size univ 4 (β • oseen r + V r) ≤
        size univ 4 (β • oseen r) + size univ 4 (V r) := by
      unfold size
      rw [show ENNReal.ofReal (4:ℝ) = 4 by norm_num]
      exact lpNorm_add_le (ho₄.const_smul β) (by norm_num)
    apply hh.trans
    apply add_le_add _ hf
    unfold size
    rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hθ₄ (abs_nonneg _)
  have hj : MemLp (jac (oseen r)) 2 (volume.restrict univ) := by
    rw [Measure.restrict_univ]; exact oseen_gradient ht
  apply (limit_stress_size (planar_fourth h hl β ht) (planar_gradient h β ht)).trans
  refine add_le_add (pow_le_pow_left₀ (size_nonneg _ _ _) hu 2)
    ((add_size_two (hj.const_smul β)).trans (add_le_add ?_ hg))
  unfold size
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hJ _ hr) (abs_nonneg _)

theorem plane_bounds_of_limit (h : LocalLimit Ω v T z V) (hl : Ladyzhenskaya univ)
    (β : ℝ) (hjac : ∀ s > 0, ∃ L > 0, ∀ t ≥ s, size univ 2 (jac (oseen t)) ≤ L) :
    PlaneBounds (planeVelocity β V) := by
  refine ⟨fun t ht => plane_solenoidal_sum (smooth_oseen _ ht).continuous (oseen_solenoidal ht)
    (h.finite t ht) β, ?_,fun t ht => ⟨_,planar_gradient h β ht⟩,?_,
    fun _ hs => total_stress_bound h hl β hjac hs⟩
  · intro t ht
    simpa only [Measure.restrict_univ] using planar_fourth h hl β ht
  · intro t ht
    have hv := planar_fourth h hl β ht
    exact (mixed_mem hv hv).sub (grad_of_exists ⟨_,planar_gradient h β ht⟩).1

end ExteriorFlow
