-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds
public import ExteriorFlow.BallAveraging
public import ExteriorFlow.Scaling
public import ExteriorFlow.ChangeVariables
public import ExteriorFlow.TransportGradient
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FormSub
public import ExteriorFlow.CompactJac
public import ExteriorFlow.TestForm
public import ExteriorFlow.FixedTests

/-! # Support of the tests in both rescaled frames -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem frame_escapes {α β : ℝ} {T : ℕ → ℝ} {z : ℕ → Plane} {ψ : Field}
    (hT : Zoom T) (hz : Frame α z β) (hp : test away ψ) (R : ℝ) :
    ∀ᶠ k in atTop, ∀ x ∈ tsupport ψ, R < ‖stretch (Real.sqrt (T k)) (z k) x‖ := by
  by_cases hs : (tsupport ψ).Nonempty
  case neg =>
    exact Filter.Eventually.of_forall fun _ x hx => (hs ⟨x, hx⟩).elim
  have hc : IsCompact (tsupport ψ) := hp.2.1
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hs continuous_norm.continuousOn
  have ha0 : a ≠ 0 := hp.2.2.1 ha
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hlower : ∀ᶠ k in atTop, ∀ x ∈ tsupport ψ, ‖a‖ ≤ ‖x + z k‖ := by
    rcases hz with ⟨hz0, _⟩ | ⟨hzInf, _⟩
    · refine Filter.Eventually.of_forall ?_
      intro k x hx
      simp only [hz0, Pi.zero_apply, add_zero]
      exact hmin hx
    · obtain ⟨b, _, hmax⟩ := hc.exists_isMaxOn hs continuous_norm.continuousOn
      filter_upwards [hzInf.eventually (eventually_ge_atTop (‖a‖ + ‖b‖))] with k hk
      intro x hx
      change ‖a‖ + ‖b‖ ≤ ‖z k‖ at hk
      have hxb : ‖x‖ ≤ ‖b‖ := hmax hx
      have htri := norm_sub_le (x + z k) x
      rw [show x + z k - x = z k by abel] at htri
      linarith only [hk, hxb, htri]
  filter_upwards [hlower, hT.1.eventually (eventually_gt_atTop ((R / ‖a‖)^2))]
    with k hlow hk
  intro x hx
  have hlt : R / ‖a‖ < Real.sqrt (T k) := by
    calc
      R / ‖a‖ ≤ |R / ‖a‖| := le_abs_self _
      _ = Real.sqrt ((R / ‖a‖)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt (T k) := Real.sqrt_lt_sqrt (sq_nonneg _) hk
  rw [stretch, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact lt_of_lt_of_le ((div_lt_iff₀ hpos).mp hlt)
    (mul_le_mul_of_nonneg_left (hlow x hx) (Real.sqrt_nonneg _))

end ExteriorFlow
