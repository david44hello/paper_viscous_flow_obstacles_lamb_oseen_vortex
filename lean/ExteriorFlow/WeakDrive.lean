-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.CompactJac
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.ProjectionPair

/-! # Recombine the two stress terms in the weak formulation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma dotIntegral_sub_matrix {Ω : Region} {A B C : Plane → Matrix2}
    (ha : MemLp A 2 (volume.restrict Ω))
    (hb : MemLp B 2 (volume.restrict Ω))
    (hc : MemLp C 2 (volume.restrict Ω)) :
    dotIntegral Ω A C - dotIntegral Ω B C = dotIntegral Ω (A - B) C := by
  have hsub : (ha.sub hb).toLp (A - B) = ha.toLp A - hb.toLp B := by
    rfl
  rw [dotIntegral_eq_inner ha hc, dotIntegral_eq_inner hb hc,
    dotIntegral_eq_inner (ha.sub hb) hc, hsub, inner_sub_left]

theorem driven_from_ns {Ω : Region} {u : PathField}
    (h : weakNS Ω u (Ici 0)) (hq : SquareControl Ω (fun t => quadratic (u t)))
    (hg : SquareControl Ω (fun t => grad Ω (u t))) : Driven Ω u (nsTensor Ω u) := by
  intro φ hφ s hs t hst
  have ht : 0 ≤ t := le_trans hs hst
  have ht' : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  have hT : 0 < t + 1 := lt_of_le_of_lt ht ht'
  obtain ⟨_, _, hqa⟩ := hq (t + 1) hT
  obtain ⟨_, _, hga⟩ := hg (t + 1) hT
  have hj : MemLp (jac φ) 2 (volume.restrict Ω) :=
    (compact_weakJac (Ω := Ω) hφ.1 hφ.2.1).1
  let rhs : ℝ → ℝ := fun r =>
    dotIntegral Ω (quadratic (u r)) (jac φ) -
      dotIntegral Ω (grad Ω (u r)) (jac φ)
  have hw : IntervalIntegrable rhs volume s t ∧
      dotIntegral Ω (u t) φ - dotIntegral Ω (u s) φ =
        ∫ r in s..t, rhs r :=
    h.2 φ hφ s hs t ht hst
  have heq : rhs =ᵐ[volume.restrict (Ioc s t)]
      (fun r => dotIntegral Ω (nsTensor Ω u r) (jac φ)) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hqa,
      (ae_restrict_iff' measurableSet_Ioo).1 hga] with r hqr hgr
    intro hr
    have hr' : r ∈ Ioo (0 : ℝ) (t + 1) :=
      ⟨lt_of_le_of_lt hs hr.1, lt_of_le_of_lt hr.2 ht'⟩
    exact dotIntegral_sub_matrix (hqr hr').1 (hgr hr').1 hj
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hi : IntegrableOn rhs (Ioc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hw.1
    exact Integrable.congr hi heq
  · rw [hw.2, intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_of_le hst]
    exact integral_congr_ae heq

end ExteriorFlow
