-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Bounds

/-! # Uniform derivative estimate on short final intervals -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma short_interval_pointwise {u v w d N K C t r : ℝ}
    (hc : 0 < C) (hN : 0 < N) (hK : 0 < K)
    (ht : 0 < t) (hr : 1 ≤ r) (htr : t ≤ 2 * r)
    (hu : 0 ≤ u) (huN : u ≤ N) (hv : 0 ≤ v) (hrv : r * v ≤ K)
    (hw : 0 ≤ w)
    (hi : d + w ≤ C * (u * v + 1 / (1 + r)) * v +
      C * (1 + u) / (1 + r)^2) :
    d ≤ C * ((2 * N * K + 2) * (2 * K) + 4 * (1 + N)) / t^2 := by
  have hp : 0 < 1 + r := by linarith
  have htv : 0 ≤ t * v := mul_nonneg ht.le hv
  have htvK : t * v ≤ 2 * K := by
    calc
      t * v ≤ 2 * r * v := mul_le_mul_of_nonneg_right htr hv
      _ = 2 * (r * v) := mul_assoc _ _ _
      _ ≤ 2 * K := mul_le_mul_of_nonneg_left hrv (by norm_num)
  have hq : t / (1 + r) ≤ 2 := by
    apply (div_le_iff₀ hp).2
    linarith
  have hq0 : 0 ≤ t / (1 + r) := div_nonneg ht.le hp.le
  have hq2 : (t / (1 + r))^2 ≤ 4 := by
    calc
      (t / (1 + r))^2 = (t / (1 + r)) * (t / (1 + r)) := sq _
      _ ≤ (2 : ℝ) * 2 := mul_le_mul hq hq hq0 (by norm_num)
      _ = 4 := by norm_num
  have huv : u * (t * v) ≤ N * (2 * K) :=
    mul_le_mul huN htvK htv hN.le
  have hfirst :
      (u * (t * v) + t / (1 + r)) * (t * v) ≤
        (2 * N * K + 2) * (2 * K) := by
    apply mul_le_mul _ htvK htv (by positivity)
    linarith only [huv, hq]
  have hsecond :
      (t / (1 + r))^2 * (1 + u) ≤ 4 * (1 + N) := by
    exact mul_le_mul hq2 (add_le_add le_rfl huN)
      (by linarith only [hu]) (by norm_num)
  apply (le_div_iff₀ (show 0 < t^2 by positivity)).2
  calc
    d * t^2 ≤
        (C * (u * v + 1 / (1 + r)) * v +
          C * (1 + u) / (1 + r)^2) * t^2 := by
      exact mul_le_mul_of_nonneg_right
        (by linarith only [hi, hw]) (sq_nonneg t)
    _ = C * ((u * (t * v) + t / (1 + r)) * (t * v) +
        (t / (1 + r))^2 * (1 + u)) := by
      rw [div_pow]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ C * ((2 * N * K + 2) * (2 * K) + 4 * (1 + N)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hc.le

theorem short_interval_estimate {n y z : ℝ → ℝ} {N K C : ℝ}
    (hr : RegularProfiles n y z) (hc : 0 < C) (hN : 0 < N) (hK : 0 < K)
    (hi : GradientInequality n y z C) (hn : ∀ r ≥ 0, n r ≤ N)
    (hy : ∀ r ≥ 1, r * y r ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 2, ∀ s ∈ Icc (3*t/4) t, y t ≤ y s + B * (t-s) / t^2 := by
  let B : ℝ := C * ((2 * N * K + 2) * (2 * K) + 4 * (1 + N))
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨B, hB, ?_⟩
  intro t ht s hs
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith only [ht, hs.1]
  have hst : s ≤ t := hs.2
  have hac := hr.grad_ac s hs0 t hst
  have hbound : ∀ᵐ r ∂volume.restrict (Ioc s t),
      deriv y r ≤ B / t^2 := by
    unfold GradientInequality at hi
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hi] with r hir
    intro hrs
    have hr1 : 1 ≤ r := by linarith only [ht, hs.1, hrs.1]
    have hr0 : 0 < r := by linarith only [hr1]
    have htr : t ≤ 2 * r := by linarith only [ht, hs.1, hrs.1]
    exact short_interval_pointwise hc hN hK ht0 hr1 htr
      (hr.nonneg r hr0.le) (hn r hr0.le) (hr.grad_nonneg r hr0.le)
      (hy r hr1) (hr.stokes_nonneg r hr0.le) (hir hr0)
  have hder : IntervalIntegrable (deriv y) volume s t :=
    hac.intervalIntegrable_deriv
  have hconst : IntervalIntegrable (fun _ : ℝ => B / t^2) volume s t :=
    intervalIntegrable_const
  have hint : y t - y s ≤ B * (t - s) / t^2 := by
    calc
      y t - y s = ∫ r in s..t, deriv y r :=
        hac.integral_deriv_eq_sub.symm
      _ ≤ ∫ _r in s..t, B / t^2 := by
        rw [intervalIntegral.integral_of_le hst,
          intervalIntegral.integral_of_le hst]
        exact MeasureTheory.integral_mono_ae hder.1 hconst.1 hbound
      _ = B * (t - s) / t^2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
  linarith only [hint]

end ExteriorFlow
