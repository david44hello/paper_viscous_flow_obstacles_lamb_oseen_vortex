-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Bounds
public import ExteriorFlow.Gronwall

/-! # From the energy budget to gradient smoothing -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma smoothing_budget {n y : ℝ → ℝ} {B N s t : ℝ}
    (hp : Profiles n y) (hb : 0 < B) (he : EnergyBudget n y B)
    (hs : 0 ≤ s) (hst : s ≤ t) (hts : t ≤ 2 * s) (hns : n s ≤ N) :
    (∫ r in s..t, y r) ≤ B * (N + 2) := by
  have ht : 0 ≤ t := hs.trans hst
  have hs₁ : 0 < 1 + s := by positivity
  have ht₁ : 0 < 1 + t := by positivity
  have hlog : Real.log (1 + t) - Real.log (1 + s) ≤ 1 := by
    rw [← Real.log_div ht₁.ne' hs₁.ne']
    have hdiv : (1 + t) / (1 + s) ≤ 2 :=
      (div_le_iff₀ hs₁).2 (by linarith)
    exact (Real.log_le_sub_one_of_pos (div_pos ht₁ hs₁)).trans (by linarith)
  calc
    (∫ r in s..t, y r) ≤ n t + (∫ r in s..t, y r) :=
      le_add_of_nonneg_left (hp.nonneg t ht)
    _ ≤ B * (n s + 1 + Real.log (1 + t) - Real.log (1 + s)) :=
      he t ht s ⟨hs, hst⟩
    _ ≤ B * (N + 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog, hns]) hb.le

private lemma smoothing_start {y : ℝ → ℝ} {t D : ℝ}
    (ht : 0 < t)
    (hy : AbsolutelyContinuousOnInterval y (t / 2) (3 * t / 4))
    (hD : (∫ r in t / 2..3 * t / 4, y r) ≤ D) :
    ∃ s ∈ Icc (t / 2) (3 * t / 4), y s ≤ 4 * D / t := by
  have hab : t / 2 ≤ 3 * t / 4 := by linarith
  have hcont : ContinuousOn y (Icc (t / 2) (3 * t / 4)) := by
    simpa only [uIcc_of_le hab] using hy.continuousOn
  have hne : (Icc (t / 2) (3 * t / 4)).Nonempty :=
    ⟨t / 2, le_rfl, hab⟩
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hyi : IntervalIntegrable y volume (t / 2) (3 * t / 4) :=
    hy.continuousOn.intervalIntegrable
  have hlow : (∫ _ in t / 2..3 * t / 4, y s) ≤
      ∫ r in t / 2..3 * t / 4, y r := by
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hyi
      (fun _ hr => hmin hr)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  refine ⟨s, hs, (le_div_iff₀ ht).2 ?_⟩
  linarith only [hlow, hD]

private lemma smoothing_rhs {C N t r u v : ℝ}
    (hc : 0 < C) (hN : 0 < N) (ht : 0 < t)
    (hr : t / 2 ≤ r) (hu : u ≤ N) (hv : 0 ≤ v) :
    C * (u * v + 1 / (1 + r)) * v + C * (1 + u) / (1 + r)^2 ≤
      C * (N * v + 2 / t) * v + C * (1 + N) / (t / 2)^2 := by
  have hp : 0 < t / 2 := by positivity
  have hd : t / 2 ≤ 1 + r := by linarith
  have hq : 0 < 1 + r := hp.trans_le hd
  have hfrac : 1 / (1 + r) ≤ 2 / t := by
    rw [div_le_div_iff₀ hq ht]
    linarith
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hv
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact add_le_add (mul_le_mul_of_nonneg_right hu hv) hfrac
  · rw [div_le_div_iff₀ (by positivity : 0 < (1 + r)^2)
        (by positivity : 0 < (t / 2)^2)]
    have hnum : C * (1 + u) ≤ C * (1 + N) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu]) hc.le
    exact mul_le_mul hnum (pow_le_pow_left₀ hp.le hd 2)
      (sq_nonneg _) (by positivity)

private lemma smoothing_gronwall {n y z : ℝ → ℝ} {C N s t D : ℝ}
    (hr : RegularProfiles n y z) (hc : 0 < C) (hN : 0 < N)
    (hi : GradientInequality n y z C)
    (hs : 0 < s) (hst : s ≤ t) (hhalf : t / 2 ≤ s)
    (hn : ∀ r ∈ Icc (t / 2) t, n r ≤ N)
    (hys : y s ≤ 4 * D / t)
    (hyD : (∫ r in s..t, y r) ≤ D) :
    y t + (∫ r in s..t, z r) ≤
      Real.exp (C * (N * D + 2)) * (4 * D / t + 4 * C * (1 + N) / t) := by
  have ht : 0 < t := hs.trans_le hst
  let a : ℝ → ℝ := fun r => C * (N * y r + 2 / t)
  let b : ℝ → ℝ := fun _ => C * (1 + N) / (t / 2)^2
  have hac := hr.grad_ac s hs t hst
  have hNy : ContinuousOn (fun r => N * y r) (uIcc s t) :=
    continuousOn_const.mul hac.continuousOn
  have hNyi : IntervalIntegrable (fun r => N * y r) volume s t :=
    hNy.intervalIntegrable
  have hconst : IntervalIntegrable (fun _ : ℝ => 2 / t) volume s t :=
    intervalIntegrable_const
  have ha : IntervalIntegrable a volume s t := by
    apply ContinuousOn.intervalIntegrable
    dsimp only [a]
    exact continuousOn_const.mul (hNy.add continuousOn_const)
  have hb : IntervalIntegrable b volume s t := by
    dsimp only [b]
    exact intervalIntegrable_const
  have hd := hr.stokes_int s hs t hst
  have hmem : ∀ᵐ r ∂volume.restrict (Ioo s t), r ∈ Ioo s t :=
    ae_restrict_mem measurableSet_Ioo
  have ha₀ : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ a r := by
    filter_upwards [hmem] with r h
    have hyr := hr.grad_nonneg r (hs.le.trans h.1.le)
    dsimp only [a]
    positivity
  have hbpos : ∀ r : ℝ, 0 ≤ b r := by
    intro r
    dsimp only [b]
    positivity
  have hb₀ : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ b r :=
    Eventually.of_forall hbpos
  have hd₀ : ∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ z r := by
    filter_upwards [hmem] with r h
    exact hr.stokes_nonneg r (hs.le.trans h.1.le)
  have hineq : ∀ᵐ r ∂volume.restrict (Ioo s t),
      deriv y r + z r ≤ a r * y r + b r := by
    unfold GradientInequality at hi
    rw [ae_restrict_iff' measurableSet_Ioi] at hi
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hi] with r h
    intro hrt
    have hr₀ : 0 < r := hs.trans hrt.1
    have hrhalf : t / 2 ≤ r := hhalf.trans hrt.1.le
    exact (h hr₀).trans
      (smoothing_rhs hc hN ht hrhalf (hn r ⟨hrhalf, hrt.2.le⟩)
        (hr.grad_nonneg r hr₀.le))
  have hG := gronwall_dissipation hst hac ha hb hd ha₀ hb₀ hd₀ hineq
  have hA : (∫ r in s..t, a r) ≤ C * (N * D + 2) := by
    dsimp only [a]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hNyi hconst,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine add_le_add (mul_le_mul_of_nonneg_left hyD hN.le) ?_
    rw [← mul_div_assoc, div_le_iff₀ ht]
    linarith
  have hB : (∫ r in s..t, b r) ≤ 4 * C * (1 + N) / t := by
    dsimp only [b]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    calc
      (t - s) * (C * (1 + N) / (t / 2)^2) ≤
          t * (C * (1 + N) / (t / 2)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * C * (1 + N) / t := by
        field_simp [ht.ne']; ring
  have hB₀ : 0 ≤ ∫ r in s..t, b r :=
    intervalIntegral.integral_nonneg hst (fun r _ => hbpos r)
  exact hG.trans (mul_le_mul (Real.exp_le_exp.mpr hA) (add_le_add hys hB)
    (add_nonneg (hr.grad_nonneg s hs.le) hB₀) (Real.exp_pos _).le)

private lemma smoothing_tail {n y z : ℝ → ℝ} {s u t : ℝ}
    (hr : RegularProfiles n y z) (hs : 0 < s) (hsu : s ≤ u) (hut : u ≤ t) :
    (∫ r in u..t, z r) ≤ ∫ r in s..t, z r := by
  have hu : 0 < u := hs.trans_le hsu
  have hzu := hr.stokes_int s hs u hsu
  have hzt := hr.stokes_int u hu t hut
  rw [← intervalIntegral.integral_add_adjacent_intervals hzu hzt]
  apply le_add_of_nonneg_left
  exact intervalIntegral.integral_nonneg hsu
    (fun r h => hr.stokes_nonneg r (hs.le.trans h.1))

theorem smoothing_estimate {n y z : ℝ → ℝ} {C B : ℝ}
    (hr : RegularProfiles n y z) (hc : 0 < C) (hb : 0 < B)
    (hi : GradientInequality n y z C) (he : EnergyBudget n y B) :
    Smoothing n y z := by
  intro N hN
  let D := B * (N + 2)
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  refine ⟨Real.exp (C * (N * D + 2)) * (4 * D + 4 * C * (1 + N)),
    by positivity, ?_⟩
  intro t ht₁ hn
  have ht : 0 < t := by linarith
  have hhalf : 0 < t / 2 := by positivity
  have hmid : t / 2 ≤ 3 * t / 4 := by linarith
  have hqt : 3 * t / 4 ≤ t := by linarith
  have hsmall : (∫ r in t / 2..3 * t / 4, y r) ≤ D :=
    smoothing_budget hr.toProfiles hb he hhalf.le hmid (by linarith)
      (hn (t / 2) ⟨le_rfl, hmid.trans hqt⟩)
  obtain ⟨s, hs, hys⟩ := smoothing_start ht
    (hr.grad_ac (t / 2) hhalf (3 * t / 4) hmid) hsmall
  have hs₀ : 0 < s := hhalf.trans_le hs.1
  have hst : s ≤ t := hs.2.trans hqt
  have hyD : (∫ r in s..t, y r) ≤ D :=
    smoothing_budget hr.toProfiles hb he hs₀.le hst (by linarith [hs.1])
      (hn s ⟨hs.1, hst⟩)
  have hG := smoothing_gronwall hr hc hN hi hs₀ hst hs.1 hn hys hyD
  have hz := smoothing_tail hr hs₀ hs.2 hqt
  unfold SmoothBound
  rw [← mul_add]
  calc
    t * (y t + (∫ r in 3 * t / 4..t, z r)) ≤
        t * (y t + (∫ r in s..t, z r)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) ht.le
    _ ≤ t * (Real.exp (C * (N * D + 2)) *
        (4 * D / t + 4 * C * (1 + N) / t)) :=
      mul_le_mul_of_nonneg_left hG ht.le
    _ = Real.exp (C * (N * D + 2)) * (4 * D + 4 * C * (1 + N)) := by
      field_simp [ht.ne']

end ExteriorFlow
