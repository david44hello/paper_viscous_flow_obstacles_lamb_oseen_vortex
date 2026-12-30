-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.FluxEstimate
public import ExteriorFlow.CorePart

/-! # The heat convolution tends to the initial term at positive time -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

private theorem norm_fatou_pos {u : ℕ → Plane → ℝ} {w : Plane → ℝ} {q : ℝ≥0∞} {M : ℝ}
    (hq : 1 ≤ q) (hm : ∀ n, MemLp (u n) q volume) (hb : ∀ n, lpNorm (u n) q volume ≤ M)
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (w x))) :
    MemLp w q volume ∧ lpNorm w q volume ≤ M := by
  have hM : 0 ≤ M := lpNorm_nonneg.trans (hb 0)
  have he (n : ℕ) : eLpNorm (u n) q volume ≤ ENNReal.ofReal M := by
    have h := ENNReal.ofReal_le_ofReal (hb n)
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal (hm n).eLpNorm_ne_top] at h
    exact h
  have ha := fun n => (hm n).aestronglyMeasurable
  have hd : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (w x)) := Eventually.of_forall ht
  have hw := aestronglyMeasurable_of_tendsto_ae atTop ha hd
  have h : eLpNorm w q volume ≤ ENNReal.ofReal M := by
    apply (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm ha w hw hd).trans
    have hle : (fun n => eLpNorm (u n) q volume) ≤ᶠ[atTop] (fun _ => ENNReal.ofReal M) :=
      Eventually.of_forall he
    simpa only [liminf_const] using liminf_le_liminf hle
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').mpr
    (h.trans_lt ENNReal.ofReal_lt_top),?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hM)

theorem from_initial_time {W : Vorticity} {F : PathField} {p q : ℝ≥0∞} {b β : ℝ}
    (hh : GaussianOperators) (he : ScalarHeat W F) (hw : LpPower 2 (-(1:ℝ)/2) W)
    (htr : InitialConvolution β W) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hk : -1 < kernelPower p q) (hb : -1 < b) (hf : LpPower p b F) :
    ∃ L : ℝ, 0 < L ∧ ∀ t > 0, MemLp (W t - β • gaussian t) q volume ∧
      lpNorm (W t - β • gaussian t) q volume ≤ L * coreIntegral (kernelPower p q) b t := by
  obtain ⟨L,hL,h⟩ := source_core hh he hw hp hpq hk hb hf
    (fun _ _ hs ht => core_integral_sub hs ht hk hb)
  refine ⟨L,hL,?_⟩
  intro t ht
  let s := fun n : ℕ => t / ((n:ℝ)+2)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hst (n : ℕ) : s n < t := div_lt_self ht (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hlim : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hs⟩
    exact (tendsto_const_nhds (x := t)).div_atTop
      (tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
        tendsto_natCast_atTop_atTop)
  let f := fun n => W t - heatAction (t-s n) (W (s n))
  refine norm_fatou_pos (u := f) (hp.trans hpq) (fun n => (h _ (hs n) _ (hst n)).1)
    (fun n => (h _ (hs n) _ (hst n)).2) ?_
  intro x
  exact (tendsto_const_nhds (x := W t x)).sub ((htr t ht x).comp hlim)

end ExteriorFlow
