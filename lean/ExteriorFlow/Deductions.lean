-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Projection
public import ExteriorFlow.FromFields
public import ExteriorFlow.DSBound
public import ExteriorFlow.StressBound

/-! # Deductions on the velocity, gradient and Stokes graph -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field} {v a : PathField}
    {S P : ℝ → Field → Field}

def LocallyAC (y : ℝ → ℝ) : Prop :=
  ∀ s > 0, ∀ t ≥ s, AbsolutelyContinuousOnInterval y s t

/-- Nonlinear and background terms from the Stokes test, before Young's inequality. -/
def StokesAt (n y z : ℝ → ℝ) (B r : ℝ) : Prop :=
  deriv y r / 2 + z r ≤
      B * Real.sqrt (Real.sqrt (n r)) * Real.sqrt (y r) *
        (Real.sqrt (z r) * Real.sqrt (Real.sqrt (z r))) +
      z r / 4 + B / (1+r) * y r + B * (1+n r) / (1+r)^2

def StokesTest (n y z : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), StokesAt n y z B r

theorem gradient_step {n y z : ℝ → ℝ} {B r : ℝ} (hB : 0 < B)
    (hr0 : 0 < r) (hn : 0 ≤ n r) (hy : 0 ≤ y r) (hz : 0 ≤ z r)
    (hr : StokesAt n y z B r) :
    let C := 32*B^4 + 2*B
    deriv y r + z r ≤ C * (n r * y r + 1 / (1+r)) * y r + C * (1+n r) / (1+r)^2 := by
  intro C
  unfold StokesAt at hr
  have h1 := young_convection hB.le hn hy hz
  have h2 : 32 * B^4 ≤ C := by unfold C; linarith
  have h3 : 2 * B ≤ C := by unfold C; linarith [pow_nonneg hB.le 4]
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ n r * y r ^ 2 by positivity)
  have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 / (1+r) * y r by positivity)
  have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (1 + n r) / (1+r)^2 by positivity)
  simp only [div_eq_mul_inv] at hr h5 h6 ⊢
  linarith only [hr,h1,h4,h5,h6]


theorem gradient_inequality {n y z : ℝ → ℝ} (hp : RegularProfiles n y z)
    (ht : StokesTest n y z) : ∃ C : ℝ, 0 < C ∧ GradientInequality n y z C := by
  obtain ⟨B,hB,h⟩ := ht
  let C := 32*B^4 + 2*B
  refine ⟨C, by unfold C; positivity, ?_⟩
  unfold GradientInequality
  filter_upwards [h,ae_restrict_mem measurableSet_Ioi] with r hr hr0
  change 0 < r at hr0
  have hn := hp.nonneg r hr0.le
  have hy := hp.grad_nonneg r hr0.le
  have hz := hp.stokes_nonneg r hr0.le
  exact gradient_step hB hr0 hn hy hz hr

theorem profiles_of_regularity (hs : Solution Ω χ α v₀ v) (hr : StrongRegularity Ω v a)
    (hac : LocallyAC (enstrophy Ω v)) :
    RegularProfiles (energy Ω v) (enstrophy Ω v) (stokesSize Ω a) := by
  refine ⟨solution_profiles hs, fun _ _ => sq_nonneg _,
    fun _ h _ h' => stokes_time_integral hr h h', hac, ?_⟩
  filter_upwards [hr.2.1] with r h
  exact stokes_pairing h

/-- The four estimates of Sections 2 and 3 on the same solution. -/
structure EnergyConclusions (Ω : Region) (v₀ : Field) (v a : PathField)
    (S : ℝ → Field → Field) : Prop where
  finite : ∀ t ≥ 0, energySpace Ω (v t)
  regular : StrongRegularity Ω v a
  profiles : RegularProfiles (energy Ω v) (enstrophy Ω v) (stokesSize Ω a)
  heat : StokesEvolution Ω S
  decay : Tendsto (fun t => size Ω 2 (S t v₀)) atTop (𝓝 0)
  energy : TwoTime Ω v
  smoothing : Smoothed Ω v a
  bounded : Bounded Ω v
  low : LowFrequency Ω v₀ v S

/-- Lemma 3.2. The linear orbit is the Stokes evolution with data v₀. -/
theorem low_of_duhamel (hS : StokesEvolution Ω S) (hf : energySpace Ω v₀)
    (hb : Bounded Ω v) (hD : DualDuhamel Ω v₀ v S) :
    LowFrequency Ω v₀ v S := by
  obtain ⟨K,hK,_,hD⟩ := hD
  obtain ⟨B,hB,he⟩ := envelope_bound hK hb
  let f := envelope (energy Ω v) (enstrophy Ω v) K
  have hint : ∀ t ≥ 0, IntervalIntegrable f volume 0 t := by
    intro t ht
    rcases ht.eq_or_lt with e | h
    · subst t; simp
    exact (envelope_integral h.le (hD t h).1).1
  have hp : ∀ t ≥ 0, 0 ≤ f t := by
    intro t ht
    unfold f envelope stress weight
    positivity
  obtain ⟨C,hC,hdual⟩ := dual_estimate hB.le hint hp he
  refine ⟨C,hC,?_⟩
  intro t ht φ hφ
  obtain ⟨g,hg,hmaj,heq⟩ := (hD t (by linarith)).2 φ hφ
  have hpair := pairing_bound (hS.finite v₀ hf t (by linarith)).1 hφ.1.1
  exact (hdual t ht _ _ _ g (size_nonneg _ _ _) hg hmaj heq).trans
    (add_le_add hpair le_rfl)

theorem energy_conclusions (hs : Solution Ω χ α v₀ v) (hr : StrongRegularity Ω v a)
    (hf : energySpace Ω v₀) (hS : StokesSpectral Ω S P)
    (hac : LocallyAC (enstrophy Ω v))
    (ht : StokesTest (energy Ω v) (enstrophy Ω v) (stokesSize Ω a))
    (hw : FrozenTest Ω χ α v) (hD : DualDuhamel Ω v₀ v S) :
    EnergyConclusions Ω v₀ v a S := by
  have hp := profiles_of_regularity hs hr hac
  obtain ⟨C,hC,hi⟩ := gradient_inequality hp ht
  have he := two_time_of_frozen hp.toProfiles hw
  have hsm := smoothing_of_two_time hp hC hi he
  have hproj := projection_of_duhamel hS hf hr.1 hD
  have hb := bounded_of_projection hp.toProfiles he hsm hproj
  exact ⟨hs.finite,hr,hp,hS.heat,hS.decay _ hf,he,hsm,hb,low_of_duhamel hS.heat hf hb hD⟩

end ExteriorFlow
