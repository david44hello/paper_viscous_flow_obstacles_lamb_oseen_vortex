-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.TestOrbit
public import ExteriorFlow.BackNorm
public import ExteriorFlow.Duhamel
public import ExteriorFlow.FormSub

/-! # Norm and restart estimates from the paired variation of constants formula -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}
    {S : ℝ → Field → Field}

theorem orbit_error (ho : IsOpen Ω) (ht : HeatTesting Ω S)
    (ha : VortexEstimates Ω χ A) (hx : ∀ r > 0, formSpace Ω (v r))
    (hl : Ladyzhenskaya Ω) (hs : Solution Ω χ α v₀ v)
    (he : OrbitIdentity Ω χ α v S) {s t : ℝ} (hs₀ : 0 ≤ s) (hst : s < t)
    (hi : IntervalIntegrable (fun r => forcingSize Ω χ α v A r / Real.sqrt (t-r)) volume s t) :
    size Ω 2 (v t - S (t-s) (v s)) ≤ ∫ r in s..t, forcingSize Ω χ α v A r / Real.sqrt (t-r) := by
  let φ := v t - S (t-s) (v s)
  have hu := hx t (hs₀.trans_lt hst)
  have hv := (ht.smooth _ (hs.finite s hs₀) _ (sub_pos.mpr hst)).1
  have hφ : formSpace Ω φ := (form_space_sub ho hu hv).1
  obtain ⟨hg,hg'⟩ := he s hs₀ t hst φ hφ
  apply norm_from_pair hst.le hu.1 hv.1 hg hi _ hg'
  · exact intervalIntegral.integral_nonneg hst.le
      (fun r hr => div_nonneg (forcing_nonneg ha.positive (hs₀.trans hr.1)) (Real.sqrt_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hb := backward_pointwise ht ha hx hl α hs₀ φ hφ r hr
    have hd := (ht.smooth _ hφ.1 _ (sub_pos.mpr hr.2)).2
    exact hb.trans ((mul_le_mul_of_nonneg_left hd (forcing_nonneg ha.positive
      (hs₀.trans hr.1.le))).trans_eq (by dsimp only [φ]; ring))

private theorem norm_triangle {f g : Field} (hg : energySpace Ω g) :
    size Ω 2 (f+g) ≤ size Ω 2 f + size Ω 2 g := by
  unfold size
  rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
  exact lpNorm_add_le' hg.1 (by norm_num)

theorem source_estimates (ho : IsOpen Ω) (ht : HeatTesting Ω S)
    (hS : StokesEvolution Ω S) (ha : VortexEstimates Ω χ A)
    (hx : ∀ r > 0, formSpace Ω (v r)) (hl : Ladyzhenskaya Ω)
    (hs : Solution Ω χ α v₀ v) (he : OrbitIdentity Ω χ α v S)
    (hi : ∀ s ≥ 0, ∀ t > s,
      IntervalIntegrable (fun r => forcingSize Ω χ α v A r / Real.sqrt (t-r)) volume s t) :
    SourceEstimates Ω χ α v₀ v S A := by
  refine ⟨fun t h φ hφ => orbit_dual ht hS ha hx hl hs he h hφ,?_,?_⟩
  · intro t h
    have h₀ : 0 < t := by linarith
    have hi' := hi 0 le_rfl t h₀
    refine ⟨hi',?_⟩
    have herr := orbit_error ho ht ha hx hl hs he le_rfl h₀ hi'
    rw [sub_zero] at herr
    have hb := norm_triangle (f := v t - S t (v 0)) (hS.finite _ (hs.finite 0 le_rfl) t h₀.le)
    rw [sub_add_cancel] at hb
    have hcongr : size Ω 2 (S t (v 0)) = size Ω 2 (S t v₀) := by
      unfold size
      rw [← toReal_eLpNorm,eLpNorm_congr_ae (hS.congr _ _ (hs.finite 0 le_rfl) hs.initial _ h₀.le),
        toReal_eLpNorm]
    rw [hcongr,add_comm] at hb
    exact hb.trans (add_le_add le_rfl herr)
  · intro t h δ hδ
    have ht₀ : 0 < t := by linarith
    have hpos := lt_add_of_pos_right t hδ
    have hi' := hi t ht₀.le _ hpos
    refine ⟨hi',?_⟩
    have herr := orbit_error ho ht ha hx hl hs he ht₀.le hpos hi'
    rw [add_sub_cancel_left] at herr
    have hpair := energy_space_sub (hS.finite _ (hs.finite t ht₀.le) δ hδ.le) (hs.finite t ht₀.le)
    have hb := norm_triangle (f := v (t+δ) - S δ (v t)) hpair
    rw [sub_add_sub_cancel,add_comm (size Ω 2 _)] at hb
    rw [enstrophy,Real.sqrt_sq (size_nonneg _ _ _)]
    exact hb.trans (add_le_add (ht.short _ (hx _ ht₀) δ hδ) herr)

end ExteriorFlow
