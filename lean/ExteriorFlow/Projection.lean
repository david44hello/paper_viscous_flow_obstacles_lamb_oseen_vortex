-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.EnergyChain
public import ExteriorFlow.Stokes
public import ExteriorFlow.Pairing
public import ExteriorFlow.LowModes

/-! # Testing Duhamel's formula on a low spectral band -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem envelope_integral {n y : ℝ → ℝ} {K t : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable (stress n y) volume 0 t) :
    IntervalIntegrable (envelope n y K) volume 0 t ∧
    (∫ r in (0:ℝ)..t, envelope n y K r) =
      K * (∫ r in (0:ℝ)..t, stress n y r) + K * Real.log (1+t) := by
  obtain ⟨hi',he⟩ := frozen_log_integral (K := K) le_rfl ht
  refine ⟨(hi.const_mul K).add hi', ?_⟩
  unfold envelope
  rw [intervalIntegral.integral_add (hi.const_mul K) hi', he,
    intervalIntegral.integral_const_mul, add_zero, Real.log_one, sub_zero]

private theorem dual_norm {t : ℝ} {g f : ℝ → ℝ} {G : ℝ}
    (ht : 0 < t) (hg : IntervalIntegrable g volume 0 t)
    (hf : IntervalIntegrable f volume 0 t)
    (h : ∀ᵐ r ∂volume.restrict (Ioo 0 t), |g r| ≤ f r * G) :
    |∫ r in (0:ℝ)..t, g r| ≤ (∫ r in (0:ℝ)..t, f r) * G := by
  rw [show volume.restrict (Ioo 0 t) = volume.restrict (Ioc 0 t)
      from Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
    ← integral_mul_const]
  apply le_trans _ (integral_mono_ae hg.1.abs (hf.1.mul_const G) h)
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 t)) g)

private theorem low_test_bound {Ω : Region} {v₀ φ : Field} {v : PathField}
    {S P : ℝ → Field → Field} {K t ρ : ℝ} {g : ℝ → ℝ}
    (hS : StokesSpectral Ω S P) (hf : energySpace Ω v₀)
    (hK : 0 < K) (h0 : size Ω 2 v₀ ≤ K)
    (ht : 0 < t) (hρ : 0 < ρ)
    (hφ : formSpace Ω φ) (hp : size Ω 2 φ ≤ 1)
    (hd : size Ω 2 (grad Ω φ) ≤ Real.sqrt (ρ^2 / (1+t)))
    (hi : IntervalIntegrable (stress (energy Ω v) (enstrophy Ω v)) volume 0 t)
    (hg : IntervalIntegrable g volume 0 t)
    (hmajor : ∀ᵐ r ∂volume.restrict (Ioo 0 t), |g r| ≤
      envelope (energy Ω v) (enstrophy Ω v) K r * size Ω 2 (grad Ω φ))
    (heq : dotIntegral Ω (v t) φ = dotIntegral Ω (S t v₀) φ + ∫ r in (0:ℝ)..t, g r) :
    dotIntegral Ω (v t) φ ≤ K + K * ρ *
        ((∫ r in (0:ℝ)..t, stress (energy Ω v) (enstrophy Ω v) r) / weight t)
        + K * ρ * Real.log (1+t) / weight t := by
  let f := envelope (energy Ω v) (enstrophy Ω v) K
  have hinit : dotIntegral Ω (S t v₀) φ ≤ K := by
    have h1 := pairing_bound (hS.heat.finite _ hf t ht.le).1 hφ.1.1
    exact (le_abs_self _).trans (h1.trans
      ((mul_le_of_le_one_right (size_nonneg _ _ _) hp).trans
        ((hS.contraction _ hf t ht.le).trans h0)))
  have hpos : 0 ≤ ∫ r in (0:ℝ)..t, f r := by
    apply intervalIntegral.integral_nonneg ht.le
    intro r hr
    have : 0 ≤ r := hr.1
    dsimp [f, envelope, stress, weight]
    positivity
  obtain ⟨hint, hval⟩ := envelope_integral (K := K) ht.le hi
  have hscale : Real.sqrt (ρ^2 / (1+t)) = ρ / weight t := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hρ.le]
    rfl
  rw [hscale] at hd
  have hforce := ((le_abs_self _).trans (dual_norm ht hg hint hmajor)).trans
    (mul_le_mul_of_nonneg_left hd hpos)
  rw [heq]
  apply (add_le_add hinit hforce).trans
  rw [hval]
  exact le_of_eq (by ring)

theorem projection_of_duhamel {Ω : Region} {v₀ : Field} {v : PathField}
    {S P : ℝ → Field → Field} (hS : StokesSpectral Ω S P) (hf : energySpace Ω v₀)
    (hX : ∀ t > 0, formSpace Ω (v t)) (hD : DualDuhamel Ω v₀ v S) :
    ProjectionEstimates Ω v P := by
  obtain ⟨K,hK,h0,hD⟩ := hD
  refine ⟨K,hK,?_⟩
  intro t ht ρ hρ _
  obtain ⟨_,hpy,hhi,φ,hφ,hp,hd,hm⟩ :=
    hS.split _ (hX t ht) (ρ^2 / (1+t)) (by positivity)
  obtain ⟨hi,hdual⟩ := hD t ht
  obtain ⟨g,hg,hmajor,heq⟩ := hdual φ hφ
  refine ⟨hpy, ?_, ?_⟩
  · dsimp only [enstrophy]
    field_simp at hhi ⊢
    linarith only [hhi]
  · exact hm.ge.trans (low_test_bound hS hf hK h0 ht hρ hφ hp hd hi hg hmajor heq)

end ExteriorFlow
