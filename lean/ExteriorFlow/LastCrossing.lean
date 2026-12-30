-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Last exit from a logarithmic energy threshold -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem last_crossing {m : ℝ → ℝ} {M t : ℝ} (ht : 0 ≤ t)
    (hm : ContinuousOn m (Icc 0 t)) (hz : m 0 < M) (he : M < m t) :
    ∃ s ∈ Ico 0 t, m s = M ∧ ∀ r ∈ Icc s t, M ≤ m r := by
  have hc : Continuous (fun x : Icc (0:ℝ) t => m x) :=
    continuousOn_iff_continuous_domRestrict.mp hm
  let S := {x : Icc (0:ℝ) t | m x = M}
  have hs : IsCompact S := (isClosed_eq hc continuous_const).isCompact
  obtain ⟨x,hx,hxm⟩ := intermediate_value_Icc ht hm (show M ∈ Icc (m 0) (m t) from ⟨hz.le, he.le⟩)
  obtain ⟨s,hs₁,hs₂⟩ := hs.exists_isMaxOn (show S.Nonempty from ⟨⟨x,hx⟩,hxm⟩)
    (continuous_subtypeVal.continuousOn)
  have hsM : m s = M := hs₁
  have hst : (s:ℝ) < t := lt_of_le_of_ne s.property.2 (fun e => he.ne (hsM.symm.trans (congrArg m e)))
  refine ⟨s, ⟨s.property.1,hst⟩, hsM, ?_⟩
  intro r hr
  by_contra! hlt
  have hr0 := s.property.1.trans hr.1
  obtain ⟨u,hu,huM⟩ := intermediate_value_Icc hr.2
    (hm.mono (Icc_subset_Icc hr0 le_rfl)) (show M ∈ Icc (m r) (m t) from ⟨hlt.le,he.le⟩)
  have hus : u ≤ s := hs₂ (a := ⟨u,hr0.trans hu.1,hu.2⟩) huM
  exact hlt.ne ((congrArg m (le_antisymm (hu.1.trans hus) hr.1)).trans hsM)

theorem log_dissipation {s t b : ℝ} {m h y : ℝ → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hm : AbsolutelyContinuousOnInterval m s t)
    (hh : AbsolutelyContinuousOnInterval h s t)
    (hp : ∀ r ∈ Icc s t, 0 < m r)
    (hy : IntervalIntegrable y volume s t)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo s t),
      deriv m r / m r + 2 * b * deriv h r ≤ 3 * b * y r - 1 / (4 * (1 + r))) :
    Real.log (m t) + 2 * b * h t - (Real.log (m s) + 2 * b * h s) ≤
      3 * b * (∫ r in s..t, y r) - (Real.log (1 + t) - Real.log (1 + s)) / 4 := by
  have hpos : ∀ r ∈ uIcc s t, 0 < m r := by simpa [uIcc_of_le hst] using hp
  have hnn : (uIcc s t).Nonempty := nonempty_uIcc
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn hnn hm.continuousOn
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn hnn hm.continuousOn
  have hlog : ContDiffOn ℝ 1 Real.log (Icc (m u) (m v)) :=
    contDiffOn_id.log (fun x hx => (lt_of_lt_of_le (hpos u hu) hx.1).ne')
  obtain ⟨K,hK⟩ := hlog.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hl : AbsolutelyContinuousOnInterval (fun x => Real.log (m x)) s t :=
    hK.comp_absolutelyContinuousOnInterval (fun x hx => ⟨hmin hx,hmax hx⟩) hm
  have h1 : ContDiffOn ℝ 1 (fun x : ℝ => Real.log (1+x)) (uIcc s t) := by
    apply ContDiffOn.log (by fun_prop)
    rw [uIcc_of_le hst]
    intro x hx
    dsimp
    linarith [hx.1]
  let F := fun x => Real.log (m x) + 2*b*h x + (1/4:ℝ)*Real.log (1+x)
  have hac : AbsolutelyContinuousOnInterval F s t :=
    (hl.add (hh.const_mul (2*b))).add (h1.absolutelyContinuousOnInterval.const_mul (1/4))
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ t := by simp [ae_iff]
  have hle : ∀ᵐ r ∂volume.restrict (Ioc s t), deriv F r ≤ 3*b*y r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Ioo] at hd
    filter_upwards [hd,hne,hm.ae_differentiableAt,hh.ae_differentiableAt] with r hdr hrt d₁ d₂
    intro hr
    have hr' : r ∈ uIcc s t := by rw [uIcc_of_le hst]; exact ⟨hr.1.le,hr.2⟩
    have hpr : 0 < 1+r := by linarith [hr.1]
    have df : HasDerivAt F (deriv m r / m r + 2*b*deriv h r + (1/4:ℝ)*(1/(1+r))) r :=
      (((d₁ hr').hasDerivAt.log (hpos r hr').ne').add
        ((d₂ hr').hasDerivAt.const_mul (2*b))).add
          ((((hasDerivAt_id' r).const_add 1).log hpr.ne').const_mul (1/4))
    rw [df.deriv, show (1/4:ℝ)*(1/(1+r)) = 1/(4*(1+r)) by field_simp]
    linarith [hdr ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩]
  have hi : (∫ r in s..t, deriv F r) ≤ (∫ r in s..t, 3*b*y r) := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
    exact integral_mono_ae hac.intervalIntegrable_deriv.1 (hy.const_mul (3*b)).1 hle
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hi
  dsimp [F] at hi
  linarith

end ExteriorFlow
