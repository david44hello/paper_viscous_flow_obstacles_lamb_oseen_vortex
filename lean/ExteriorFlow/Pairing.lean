-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip

/-! # Stokes pairing and Cauchy–Schwarz -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem dotIntegral_eq_inner {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Region} {f g : Plane → E}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    dotIntegral Ω f g = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [dotIntegral, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp only [hfx, hgx]

theorem norm_toLp_eq_size {E : Type} [NormedAddCommGroup E]
    {Ω : Region} {f : Plane → E} (hf : MemLp f 2 (volume.restrict Ω)) :
    ‖hf.toLp f‖ = size Ω 2 f := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  simp [size, Lp.norm_toLp, lpNorm]

theorem pairing_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Ω : Region} {f g : Plane → E}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    |dotIntegral Ω f g| ≤ size Ω 2 f * size Ω 2 g := by
  rw [dotIntegral_eq_inner hf hg, ← norm_toLp_eq_size hf, ← norm_toLp_eq_size hg]
  exact abs_real_inner_le_norm _ _

theorem stokes_pairing {Ω : Region} {v a : Field} (h : stokesGraph Ω v a) :
    (size Ω 2 (grad Ω v) ^ 2) ^ 2 ≤ size Ω 2 v ^ 2 * size Ω 2 a ^ 2 := by
  have hgrad : MemLp (grad Ω v) 2 (volume.restrict Ω) :=
    (grad_of_exists h.1.2.1).1
  have hb := pairing_bound h.2.1.1 h.1.1.1
  rw [h.2.2 v h.1, dotIntegral_eq_inner hgrad hgrad,
    real_inner_self_eq_norm_sq, norm_toLp_eq_size hgrad,
    abs_of_nonneg (sq_nonneg _)] at hb
  calc
    (size Ω 2 (grad Ω v) ^ 2) ^ 2 ≤ (size Ω 2 a * size Ω 2 v) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hb 2
    _ = size Ω 2 v ^ 2 * size Ω 2 a ^ 2 := by rw [mul_pow, mul_comm]

end ExteriorFlow
