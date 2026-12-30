-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.FluxEstimate
public import ExteriorFlow.LpRestart
public import ExteriorFlow.ShortHeat
public import ExteriorFlow.CorePart

/-! # Continuity of the forced heat equation by comparison with free evolutions -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

variable {W : Vorticity} {F : PathField} {p q : ℝ≥0∞} {b : ℝ}

theorem short_kernel_cost {s t a : ℝ} (ht : s < t) (ha : -1 < a) (C : ℝ) :
    IntervalIntegrable (fun r => (t-r)^a * C) volume s t ∧
    (∫ r in s..t, (t-r)^a * C) = (C/(a+1)) * (t-s)^(a+1) := by
  have ha' : 0 < a+1 := by linarith
  have ht' := sub_pos.mpr ht
  have hi : IntervalIntegrable (fun r => (t-r)^a) volume s t := by
    by_contra hn
    have h := intervalIntegral.integral_undef hn
    rw [kernel_integral ht ha] at h
    exact (by positivity : 0 < (t-s)^(a+1) / (a+1)).ne' h
  refine ⟨hi.mul_const C,?_⟩
  rw [intervalIntegral.integral_mul_const,kernel_integral ht ha]
  ring

theorem forced_continuity [Fact (1 ≤ q)] (hh : GaussianOperators)
    (he : ScalarHeat W F) (hw : LpPower 2 (-(1:ℝ)/2) W) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hk : -1 < kernelPower p q) (hf : LpPower p b F)
    (hm : ∀ t > 0, MemLp (W t) q volume) :
    ContinuousOn (fun t => inLpReal q (W t)) (Ioi 0) := by
  let G := fun s t => inLpReal q (heatAction (t-s) (W s))
  apply continuous_from_left_orbit (G := G)
  · intro s hs
    exact (hh.continuous q _ (hm s hs)).comp
      ((continuous_id.sub continuous_const).continuousOn (s := Ioi s))
      (fun _ h => sub_pos.mpr h)
  obtain ⟨K,hK,hsb⟩ := source_bound hh he hw hp hpq hk hf
  obtain ⟨C,hC,hf⟩ := hf
  intro a ha d _
  have hcont : ContinuousOn (fun r : ℝ => C * r^b) (Icc a d) := by
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const (fun r hr => Or.inl (ha.trans_le hr.1).ne')
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hcont
  let D := |B|+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hpos : 0 < kernelPower p q + 1 := by linarith
  refine ⟨K*(D/(kernelPower p q+1)),kernelPower p q+1,by positivity,hpos,?_⟩
  intro s hs t ht
  have hst := ht.1
  have hs₀ := ha.trans_le hs.1
  have ht₀ := hs₀.trans hst
  have hmajor (r : ℝ) (hr : r ∈ Ioo s t) : lpNorm (F r) p volume ≤ D := by
    have hle : C*r^b ≤ B := hB ⟨r, ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩,rfl⟩
    exact (hf _ (hs₀.trans hr.1)).2.trans (hle.trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨hi,hval⟩ := short_kernel_cost hst hk D
  obtain ⟨_,hest⟩ := hsb s t hs₀ hst (fun _ => D) hmajor hi
  obtain ⟨_,_,hheat⟩ := hh.heat q q (hp.trans hpq) le_rfl
  unfold G
  rw [scalar_lp_dist (hm _ ht₀) (hheat _ (sub_pos.mpr hst) _ (hm _ hs₀)).1]
  rw [hval,← mul_assoc] at hest
  exact hest

end ExteriorFlow
