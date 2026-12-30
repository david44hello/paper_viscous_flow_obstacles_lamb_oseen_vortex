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
public import ExteriorFlow.CurlTrace
public import ExteriorFlow.PerpSolenoidal
public import ExteriorFlow.PerpAdmissible
public import ExteriorFlow.PointCut
public import ExteriorFlow.Pairing

/-! # Concentration on a shrinking ball implies weak convergence to zero -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma disk_sq_integral {E : Type} [NormedAddCommGroup E]
    {u : Plane → E} (hu : MemLp u 2 volume) :
    Integrable (fun x => ‖u x‖ ^ 2) volume ∧
      (∫ x, ‖u x‖ ^ 2) = size univ 2 u ^ 2 := by
  simpa using
    (integral_extended_power (Ω := univ) (f := u) (p := 2)
      MeasurableSet.univ (by decide) (by simpa using hu))

private lemma disk_radius_tendsto :
    Tendsto (fun n => 2 / smallScale n) atTop (𝓝 0) := by
  have hs : Tendsto smallScale atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold smallScale
    exact hN.le.trans (hcast.trans (le_add_of_nonneg_right zero_le_one))
  exact tendsto_const_nhds.div_atTop hs

private lemma disk_cut_size {E : Type} [NormedAddCommGroup E]
    {g : Plane → E} (hg : MemLp g 2 volume) :
    Tendsto (fun n => size univ 2
      ((Metric.closedBall (0 : Plane) (2 / smallScale n)).indicator g))
      atTop (𝓝 0) := by
  let D : ℕ → Region := fun n => Metric.closedBall 0 (2 / smallScale n)
  let cut : ℕ → Plane → E := fun n => (D n).indicator g
  have hcut : ∀ n, MemLp (cut n) 2 volume := by
    intro n
    have hD : MeasurableSet (D n) := Metric.isClosed_closedBall.measurableSet
    exact hg.indicator hD.nullMeasurableSet
  have hne : ∀ᵐ x : Plane ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  have ht : Tendsto (fun n => ∫ x, ‖cut n x‖ ^ 2) atTop
      (𝓝 (∫ _x : Plane, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ ^ 2)
      (fun n => (disk_sq_integral (hcut n)).1.aestronglyMeasurable)
      (disk_sq_integral hg).1 ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ D n
      · simp [cut, hx]
      · simp [cut, hx]
    · filter_upwards [hne] with x hx
      refine (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' ?_
      filter_upwards [disk_radius_tendsto.eventually
        (Iio_mem_nhds (norm_pos_iff.mpr hx))] with n hn
      have hout : x ∉ D n := by
        change x ∉ Metric.closedBall (0 : Plane) (2 / smallScale n)
        rw [Metric.mem_closedBall, dist_zero_right]
        exact not_le_of_gt hn
      simp [cut, hout]
  have heq (n : ℕ) : (∫ x, ‖cut n x‖ ^ 2) = size univ 2 (cut n) ^ 2 :=
    (disk_sq_integral (hcut n)).2
  have hsq : Tendsto (fun n => size univ 2 (cut n) ^ 2) atTop (𝓝 0) := by
    simpa only [heq, integral_zero] using ht
  have hsqrt (n : ℕ) :
      Real.sqrt (size univ 2 (cut n) ^ 2) = size univ 2 (cut n) :=
    Real.sqrt_sq (size_nonneg _ _ _)
  change Tendsto (fun n => size univ 2 (cut n)) atTop (𝓝 0)
  simpa only [hsqrt, Real.sqrt_zero] using hsq.sqrt

theorem small_disk_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : Plane → E} {f : ℕ → Plane → E} {C : ℝ}
    (hg : MemLp g 2 volume) (hf : ∀ n, MemLp (f n) 2 volume)
    (hb : ∀ n, size univ 2 (f n) ≤ C)
    (hz : ∀ n x, 2 / smallScale n < ‖x‖ → f n x = 0) :
    Tendsto (fun n => dotIntegral univ g (f n)) atTop (𝓝 0) := by
  let D : ℕ → Region := fun n => Metric.closedBall 0 (2 / smallScale n)
  let cut : ℕ → Plane → E := fun n => (D n).indicator g
  have hcut (n : ℕ) : MemLp (cut n) 2 volume := by
    have hD : MeasurableSet (D n) := Metric.isClosed_closedBall.measurableSet
    exact hg.indicator hD.nullMeasurableSet
  have heq (n : ℕ) :
      dotIntegral univ g (f n) = dotIntegral univ (cut n) (f n) := by
    unfold dotIntegral
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D n
    · simp [cut, hx]
    · have hout : 2 / smallScale n < ‖x‖ := by
        change x ∉ Metric.closedBall (0 : Plane) (2 / smallScale n) at hx
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx
      simp [hz n x hout]
  have hp (n : ℕ) :
      |dotIntegral univ g (f n)| ≤ size univ 2 (cut n) * C := by
    rw [heq n]
    exact (pairing_bound (Ω := univ) (f := cut n) (g := f n)
      (by simpa using hcut n) (by simpa using hf n)).trans
        (mul_le_mul_of_nonneg_left (hb n) (size_nonneg _ _ _))
  have hs : Tendsto (fun n => size univ 2 (cut n)) atTop (𝓝 0) :=
    disk_cut_size hg
  have ht : Tendsto (fun n => size univ 2 (cut n) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      hs.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with n hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hp n) hn

end ExteriorFlow
