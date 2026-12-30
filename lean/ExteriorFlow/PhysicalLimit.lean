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
public import ExteriorFlow.BiotBounds

/-! # Pointwise convergence of the scaled angular term in the two frames -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem vortex_cutoff_limit {Ω : Region} {χ : Plane → ℝ}
    (hχ : Cutoff Ω χ) {T : ℕ → ℝ} (hT : Zoom T)
    (α : ℝ) (y : ℕ → Plane) {a : ℝ} (ha : 0 < a)
    (hy : ∀ᶠ k in atTop, a ≤ ‖y k‖)
    {v : ℕ → Plane} {u : Plane} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun k => α • (χ (Real.sqrt (T k) • y k) • v k))
      atTop (𝓝 (α • u)) := by
  obtain ⟨R, _, _, _, hlarge⟩ := hχ.radii
  have hα : Tendsto (fun _ : ℕ => α) atTop (𝓝 α) := tendsto_const_nhds
  have hlim : Tendsto (fun k => α • v k) atTop (𝓝 (α • u)) :=
    hα.smul hv
  refine hlim.congr' ?_
  filter_upwards [hy, hT.1.eventually (eventually_ge_atTop ((2 * R / a)^2))]
    with k hk hTk
  have hs : 2 * R / a ≤ Real.sqrt (T k) := by
    calc
      2 * R / a ≤ |2 * R / a| := le_abs_self _
      _ = Real.sqrt ((2 * R / a)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (T k) := Real.sqrt_le_sqrt hTk
  have hr : 2 * R ≤ ‖Real.sqrt (T k) • y k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ((div_le_iff₀ ha).mp hs).trans
      (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _))
  rw [hlarge _ hr, one_smul]

private theorem vortex_time_limit {T : ℕ → ℝ} (hT : Zoom T)
    {t : ℝ} (ht : 0 < t) {x : Plane} (hx : x ≠ 0) :
    Tendsto (fun k => oseen (t + (T k)⁻¹) x) atTop (𝓝 (oseen t x)) := by
  have hinv : Tendsto (fun k => (T k)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hT.1
  have htime : Tendsto (fun k => t + (T k)⁻¹) atTop (𝓝 t) := by
    have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    simpa only [add_zero] using hc.add hinv
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcont : ContinuousAt (fun s : ℝ => oseen s x) t := by
    unfold oseen
    fun_prop (disch := positivity)
  exact hcont.tendsto.comp htime

private theorem vortex_translated_norm {z : ℕ → Plane}
    (hz : Tendsto (fun k => ‖z k‖) atTop atTop) (x : Plane) :
    Tendsto (fun k => ‖x + z k‖) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [hz.eventually (eventually_ge_atTop (b + ‖x‖))] with k hk
  change b + ‖x‖ ≤ ‖z k‖ at hk
  have htri := norm_sub_le (x + z k) x
  rw [show x + z k - x = z k by abel] at htri
  linarith

private theorem vortex_escaping_limit {T : ℕ → ℝ} (hT : Zoom T)
    {t : ℝ} (ht : 0 < t) {y : ℕ → Plane}
    (hy : Tendsto (fun k => ‖y k‖) atTop atTop) :
    Tendsto (fun k => oseen (t + (T k)⁻¹) (y k)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k => ‖y k‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hinv.eventually (Iio_mem_nhds hε)] with k hk
  change ‖y k‖⁻¹ < ε at hk
  have hTk : 0 < T k := lt_of_lt_of_le zero_lt_one (hT.2 k)
  have ht' : 0 < t + (T k)⁻¹ := by positivity
  rw [dist_zero_right]
  exact lt_of_le_of_lt (vortex_tail ht' (y k)) hk

theorem vortex_frame {Ω : Region} {χ : Plane → ℝ} (hχ : Cutoff Ω χ)
    {T : ℕ → ℝ} {z : ℕ → Plane} {α β : ℝ} (hT : Zoom T) (hz : Frame α z β)
    {t : ℝ} (ht : 0 < t) (x : Plane) :
    Tendsto (fun k => α • (χ (stretch (Real.sqrt (T k)) (z k) x) •
      oseen (t + (T k)⁻¹) (x+z k))) atTop (𝓝 (β • oseen t x)) := by
  rcases hz with ⟨hz, hβ⟩ | ⟨hz, hβ⟩
  · subst z
    subst β
    simp only [stretch, Pi.zero_apply, add_zero]
    by_cases hx : x = 0
    · subst x
      have hzero (s : ℝ) : oseen s 0 = 0 := by
        simp [oseen]
      simp only [hzero, smul_zero]
      exact tendsto_const_nhds
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact vortex_cutoff_limit hχ hT α (fun _ => x) hxpos
        (Eventually.of_forall fun _ => le_rfl) (vortex_time_limit hT ht hx)
  · subst β
    have hnorm := vortex_translated_norm hz x
    have hv := vortex_escaping_limit hT ht (y := fun k => x + z k) hnorm
    simpa only [stretch, zero_smul, smul_zero] using
      (vortex_cutoff_limit hχ hT α (fun k => x + z k) zero_lt_one
        (hnorm.eventually (eventually_ge_atTop 1)) hv)

end ExteriorFlow
