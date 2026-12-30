-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Stokes
public import ExteriorFlow.StokesResolution
public import ExteriorFlow.DualMax
public import ExteriorFlow.Injectivity
public import ExteriorFlow.OrbitDerivative
public import ExteriorFlow.EssentialSup
public import ExteriorFlow.DSBound
public import ExteriorFlow.ProjectionPair
public import ExteriorFlow.Witness

/-! # Supremum estimate from the Stokes semigroup -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

def SupremumEstimate (Ω : Region) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ u a, stokesGraph Ω u a →
    MemLp u ⊤ (volume.restrict Ω) ∧
    lpNorm u ⊤ (volume.restrict Ω) ≤ K * Real.sqrt (size Ω 2 u) * Real.sqrt (size Ω 2 a)

private theorem integral_half_power {h : ℝ} (hh : 0 < h) :
    (∫ r in (0:ℝ)..h, 1 / Real.sqrt r) = 2 * Real.sqrt h := by
  have hid : (∫ r in (0:ℝ)..h, 1 / Real.sqrt r) =
      ∫ r in (0:ℝ)..h, r ^ (-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    intro r hr
    change 1 / Real.sqrt r = r ^ (-(1/2:ℝ))
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hr.1, one_div]
  rw [hid, integral_rpow (Or.inl (by norm_num : -(1/2:ℝ) > -1))]
  norm_num [Real.sqrt_eq_rpow]
  ring

private theorem integrated_orbit {Ω : Region} {S : ℝ → Field → Field}
    (hs : StokesEvolution Ω S) {K : ℝ} (hK : 0 < K)
    (hd : ∀ f, energySpace Ω f → ∀ r > 0,
      MemLp (S r f) ⊤ (volume.restrict Ω) ∧
      lpNorm (S r f) ⊤ (volume.restrict Ω) ≤ K / Real.sqrt r * size Ω 2 f)
    {u a : Field} (ha : stokesGraph Ω u a) {h : ℝ} (hh : 0 < h) :
    MemLp u ⊤ (volume.restrict Ω) ∧
    lpNorm u ⊤ (volume.restrict Ω) ≤
      K / Real.sqrt h * size Ω 2 u + K * size Ω 2 a * (2 * Real.sqrt h) := by
  have h₀ := size_nonneg Ω 2 a
  have h₁ := size_nonneg Ω 2 u
  apply bounded_of_pairings ha.1.1.1 (by positivity)
  intro f hf hfi
  let L := ∫ x in Ω, ‖f x‖
  let p := fun (v : Field) (r : ℝ) => inner ℝ (inL2 Ω (S r v)) (inL2 Ω f)
  have hc (v : Field) (hv : energySpace Ω v) : ContinuousOn (p v) (Icc 0 h) :=
    ((hs.continuous v hv).mono Icc_subset_Ici_self).inner continuousOn_const
  have hi : IntervalIntegrable (p a) volume 0 h :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hh.le]; exact hc _ ha.2.1)
  have he : (∫ r in (0:ℝ)..h, -(p a r)) = p u h - p u 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le (hc _ ha.1.1) ?_ hi.neg
    intro r hr
    simpa [p] using (orbit_graph_derivative hs ha hr.1).inner ℝ (hasDerivAt_const r (inL2 Ω f))
  rw [intervalIntegral.integral_neg] at he
  have hb (v : Field) (hv : energySpace Ω v) (r : ℝ) (hr : 0 < r) :
      p v r ≤ K / Real.sqrt r * size Ω 2 v * L := by
    obtain ⟨hm,hb⟩ := hd v hv r hr
    rw [show p v r = dotIntegral Ω (S r v) f from test_l2_class (hs.finite _ hv r hr.le).1 hf]
    exact bounded_pairing (hs.finite _ hv r hr.le).1 hf hfi
      ((spatial_top_bound hm).mono (fun _ hx => hx.trans hb))
  have hj : IntervalIntegrable (fun r => 1 / Real.sqrt r) volume 0 h := by
    by_contra hno
    have he' := intervalIntegral.integral_undef hno
    rw [integral_half_power hh] at he'
    exact (by positivity : 0 < 2 * Real.sqrt h).ne' he'
  have hi' : (∫ r in (0:ℝ)..h, p a r) ≤ ∫ r in (0:ℝ)..h,
      (K * size Ω 2 a * L) * (1 / Real.sqrt r) := by
    rw [intervalIntegral.integral_of_le hh.le,intervalIntegral.integral_of_le hh.le]
    refine integral_mono_ae hi.1 (hj.const_mul _).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hb a ha.2.1 _ hr.1).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul,integral_half_power hh] at hi'
  have hz : p u 0 = dotIntegral Ω u f := by
    unfold p
    rw [orbit_initial hs ha.1.1,test_l2_class ha.1.1.1 hf]
  rw [← hz]
  change p u 0 ≤ _ * L
  linarith only [he,hi',hb u ha.1.1 h hh]

theorem supremum_from_heat {Ω : Region} {S P : ℝ → Field → Field}
    (hD : DanShibata Ω S) (hs : StokesCalculus Ω S P) : SupremumEstimate Ω := by
  obtain ⟨K,hK,hd⟩ := hD
  refine ⟨2*(2*K),by positivity,?_⟩
  intro u a ha
  have hrep := fun h (hh : 0 < h) => integrated_orbit hs.heat hK hd ha hh
  refine ⟨(hrep 1 zero_lt_one).1,?_⟩
  have hu0 := size_nonneg Ω 2 u
  rcases hu0.eq_or_lt with hz | hu
  · have h₀ : u =ᵐ[volume.restrict Ω] 0 := by
      apply pairing_zero ha.1.1 (zero_energySpace Ω)
      simp [← hz]
    have : eLpNorm u ⊤ (volume.restrict Ω) = 0 := by
      rw [eLpNorm_congr_ae h₀]; simp
    simp [lpNorm,this,← hz]
  have ha0 := positive_stokes_image (hs.spectral u ha.1.1) ha hu
  apply optimize_heat hu ha0
  intro t ht
  have hb := (hrep t ht).2
  have hpos : 0 ≤ K * size Ω 2 u / Real.sqrt t := by positivity
  simp only [div_eq_mul_inv] at hb hpos ⊢
  linarith only [hb,hpos]

end ExteriorFlow
