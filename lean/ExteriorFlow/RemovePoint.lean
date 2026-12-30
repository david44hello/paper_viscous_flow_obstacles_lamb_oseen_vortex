-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.PuncturedEquation
public import ExteriorFlow.Puncture

/-! # Removal of a point from the weak equation by shrinking solenoidal corrections -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {U : PathField} {ψ : Field} {q : ℕ → Field}

private theorem dual_sub {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Ω : Region} {f g w : Plane → E} (hw : MemLp w 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    dotIntegral Ω w (f-g) = dotIntegral Ω w f - dotIntegral Ω w g := by
  rw [dotIntegral_eq_inner hw (hf.sub hg),dotIntegral_eq_inner hw hf,
    dotIntegral_eq_inner hw hg, ← inner_sub_right, MemLp.toLp_sub]

private theorem confined_tests (hp : test univ ψ) (hq : pointApprox ψ q) :
    ∃ R > 0, tsupport ψ ⊆ Metric.ball (0:Plane) R ∧
      ∀ n, tsupport (q n) ⊆ Metric.ball (0:Plane) R := by
  obtain ⟨L,hL,hsub⟩ := compact_test_ball hp.2.1
  obtain ⟨_,_,h⟩ := hq.2
  let R := max L 2
  have hR : 0 < R := hL.trans_le (le_max_left _ _)
  have hs : tsupport ψ ⊆ Metric.ball (0:Plane) R :=
    hsub.trans (Metric.ball_subset_ball (le_max_left _ _))
  refine ⟨R+1,by positivity,hs.trans (Metric.ball_subset_ball (by linarith)),?_⟩
  intro n
  refine Subset.trans (closure_minimal ?_ Metric.isClosed_closedBall)
    (Metric.closedBall_subset_ball (lt_add_one R))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hh
  have h2 : 2 / smallScale n ≤ 2 :=
    div_le_self (by norm_num) (by simp [smallScale])
  have he := ((h n).2.2 x ((h2.trans (le_max_right L 2)).trans_lt hh)).1
  have hxψ : x ∈ Function.support ψ := by
    change ψ x ≠ 0
    rw [← he]
    exact hx
  have hxR := hs (subset_closure hxψ)
  rw [Metric.mem_ball,dist_zero_right] at hxR
  exact hh.not_ge hxR.le

theorem endpoint_pass {u : Field} (hu : localL2 u) (hp : test univ ψ)
    (hq : pointApprox ψ q) :
    Tendsto (fun n => dotIntegral univ u (q n)) atTop (𝓝 (dotIntegral univ u ψ)) := by
  obtain ⟨R,hR,hψ,hφ⟩ := confined_tests hp hq
  let D := Metric.ball (0:Plane) R
  have hf : MemLp ψ 2 (volume.restrict univ) := (test_formSpace isOpen_univ hp).1.1.1
  have hg (n : ℕ) := (test_formSpace isOpen_univ (test_univ (hq.1 n))).1.1.1
  have hm := Measure.restrict_mono (μ := (volume : Measure Plane)) (subset_univ D) le_rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := (point_size_limit hq).const_mul (size D 2 u)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq, compact_test_pairing measurableSet_ball (hφ n),
    compact_test_pairing measurableSet_ball hψ,
    ← dual_sub (hu R hR) ((hg n).mono_measure hm) (hf.mono_measure hm)]
  exact ((pairing_bound (hu R hR) (((hg n).sub hf).mono_measure hm)).trans
    (mul_le_mul_of_nonneg_left (size_le_full ((hg n).sub hf) D) (size_nonneg _ _ _))).trans_lt hn

private theorem derivative_pass {F : Plane → Matrix2}
    (hf : MemLp F 2 (volume.restrict univ)) (hp : test univ ψ) (hq : pointApprox ψ q) :
    Tendsto (fun n => dotIntegral univ F (jac (q n))) atTop (𝓝 (dotIntegral univ F (jac ψ))) := by
  have hj := (compact_weakJac (Ω := univ) hp.1 hp.2.1).1
  have hj' (n : ℕ) := (compact_weakJac (Ω := univ) (hq.1 n).1 (hq.1 n).2.1).1
  have hm (n : ℕ) : MemLp (jac (q n)-jac ψ) 2 volume := by
    simpa only [Measure.restrict_univ] using (hj' n).sub hj
  obtain ⟨C,_,h⟩ := hq.2
  have hg : MemLp F 2 volume := by simpa only [Measure.restrict_univ] using hf
  have ht := small_disk_pair hg hm (fun n => (h n).1) (fun n x hx => by
    simp only [Pi.sub_apply,((h n).2.2 x hx).2,sub_self])
  have ht' := ht.add (tendsto_const_nhds (x := dotIntegral univ F (jac ψ)))
  rw [zero_add] at ht'
  exact ht'.congr' (Eventually.of_forall fun n => by rw [dual_sub hf (hj' n) hj, sub_add_cancel])

theorem remove_point (hb : PlaneBounds U) (htest : PointTests)
    (he : ∀ φ, test away φ → balance U φ) : weakNS univ U (Ioi 0) := by
  refine ⟨hb.div,?_⟩
  intro ψ hp s hs t ht hst
  obtain ⟨q,hq⟩ := htest ψ hp
  obtain ⟨C,hC,hgrad⟩ := hq.2
  obtain ⟨M,hM,hm⟩ := hb.uniform s hs
  have hJ := (compact_weakJac (Ω := univ) hp.1 hp.2.1).1
  have hid (r : ℝ) (hr : r ∈ Icc s t) := hb.tensor (lt_of_lt_of_le hs hr.1) hp
  refine weak_time_pass (f := fun n r => dotIntegral univ (nsTensor univ U r) (jac (q n)))
    (C := M*(C + size univ 2 (jac ψ))) hst
    (Eventually.of_forall fun n => he _ (hq.1 n) s hs t hst) ?_ ?_
    (endpoint_pass (local_of_four (hb.fourth s hs)) hp hq)
    (endpoint_pass (local_of_four (hb.fourth t ht)) hp hq)
  · refine Eventually.of_forall fun n r hr => ?_
    have hj := (compact_weakJac (Ω := univ) (hq.1 n).1 (hq.1 n).2.1).1
    have hle := (add_size_two (g := jac ψ) (hj.sub hJ)).trans
      (add_le_add (hgrad n).1 le_rfl)
    rw [sub_add_cancel] at hle
    exact (pairing_bound (hb.stress _ (lt_of_lt_of_le hs hr.1)) hj).trans
      (mul_le_mul (hm r hr.1) hle (size_nonneg _ _ _) hM.le)
  · intro r hr
    unfold quadratic at hid
    rw [← hid r hr]
    exact derivative_pass (hb.stress r (lt_of_lt_of_le hs hr.1)) hp hq

end ExteriorFlow
