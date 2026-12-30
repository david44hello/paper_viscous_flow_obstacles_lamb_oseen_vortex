-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Deductions
public import ExteriorFlow.ProjectionPair

/-! # Uniqueness in the energy class and the positive-time differential inequality -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field} {v w a : PathField}

/-- The global existence input of Gallay–Maekawa (Remark 3.3 and Section 4),
in the energy class and cutoff of this problem. Applying the source to a
different cutoff requires identifying the two solution formulations. -/
def EnergyExistence (Ω : Region) (χ : Plane → ℝ) (α : ℝ) : Prop :=
  ∀ v₀, energySpace Ω v₀ → ∃ v, Solution Ω χ α v₀ v

/-- The result of testing the difference equation. This is an analytic
hypothesis of the uniqueness reduction. -/
def DifferenceTest (Ω : Region) (v w : PathField) : Prop :=
  ∀ t ≥ 0, AbsolutelyContinuousOnInterval (energy Ω (w-v)) 0 t ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ r ∂volume.restrict (Ioo 0 t),
      deriv (energy Ω (w-v)) r ≤
        (C * enstrophy Ω v r + C / (1+r)) * energy Ω (w-v) r

private theorem same_data (hv : Solution Ω χ α v₀ v) (hw : Solution Ω χ α v₀ w) :
    energy Ω (w-v) 0 = 0 := by
  have he : (w-v) 0 =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hv.initial,hw.initial] with x h1 h2
    simp [h1,h2]
  have hzero := eLpNorm_congr_ae (p := ENNReal.ofReal 2) he
  simp only [energy,size,lpNorm,hzero,eLpNorm_zero]
  simp

theorem uniqueness_of_test (hv : Solution Ω χ α v₀ v) (hw : Solution Ω χ α v₀ w)
    (htest : DifferenceTest Ω v w) : SameFlow Ω (Ici 0) w v := by
  intro t ht
  change 0 ≤ t at ht
  obtain ⟨hac,C,hC,hder⟩ := htest t ht
  have hy := (solution_profiles hv).locally_integrable t ht
  have hi := (hy.const_mul C).add (frozen_log_integral (K := C) le_rfl ht).1
  have hz : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 t := intervalIntegrable_const
  have hp : ∀ᵐ r ∂volume.restrict (Ioo 0 t), 0 ≤ C * enstrophy Ω v r + C/(1+r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have := hr.1
    unfold enstrophy
    positivity
  have hd := gronwall_dissipation ht hac hi hz hz hp
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
    (by simpa only [Pi.add_apply,add_zero] using hder)
  have hb : energy Ω (w-v) t ≤ 0 := by simpa [same_data hv hw] using hd
  exact pairing_zero (hw.finite t ht) (hv.finite t ht) (le_antisymm hb (sq_nonneg _))

/-- Analytic steps needed between energy existence and the Stokes test.
Strong regularity and the quadratic-form chain rule are separate obligations. -/
structure PositiveTime (Ω : Region) (v a : PathField) : Prop where
  strong : StrongRegularity Ω v a
  absolute : LocallyAC (enstrophy Ω v)
  test : StokesTest (energy Ω v) (enstrophy Ω v) (stokesSize Ω a)

def Regularization (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field) : Prop :=
  ∀ v, Solution Ω χ α v₀ v → ∃ a, PositiveTime Ω v a

def DifferenceEstimates (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field) : Prop :=
  ∀ v w, Solution Ω χ α v₀ v → Solution Ω χ α v₀ w → DifferenceTest Ω v w

/-- Proposition 2.1 conditional on energy existence, the positive-time
estimates and testing the difference equation. -/
theorem well_posed_of_tests (hf : energySpace Ω v₀)
    (hex : EnergyExistence Ω χ α) (hreg : Regularization Ω χ α v₀)
    (hdiff : DifferenceEstimates Ω χ α v₀) : WellPosed Ω χ α v₀ := by
  obtain ⟨v,hv⟩ := hex _ hf
  obtain ⟨a,ha⟩ := hreg _ hv
  have hp := profiles_of_regularity hv ha.strong ha.absolute
  exact ⟨v,a,hv,fun w hw => uniqueness_of_test hv hw (hdiff _ _ hv hw),
    ha.strong,ha.absolute,gradient_inequality hp ha.test⟩

end ExteriorFlow
