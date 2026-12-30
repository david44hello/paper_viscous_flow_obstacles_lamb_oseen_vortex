-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.FixedApprox
public import ExteriorFlow.Existence
public import ExteriorFlow.Conclusion
public import ExteriorFlow.Rescaling
public import ExteriorFlow.CurlRigidity
public import ExteriorFlow.LocalEnergy
public import ExteriorFlow.RescaleTime

/-! # A conditional reduction of all exterior conclusions -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- Inputs for the exterior-domain reduction. Each open argument has its own
predicate. Only energy existence, spectral calculus and interpolation are
background inputs here. -/
structure ExteriorInputs (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field)
    (S P : ℝ → Field → Field) : Prop where
  existence : EnergyExistence Ω χ α
  spectral : StokesSpectral Ω S P
  interpolation : Interpolation Ω
  regularization : Regularization Ω χ α v₀
  comparison : DifferenceEstimates Ω χ α v₀
  frozen : ∀ v a, Solution Ω χ α v₀ v → PositiveTime Ω v a → FrozenTest Ω χ α v
  dual : ∀ v a, Solution Ω χ α v₀ v → PositiveTime Ω v a → DualDuhamel Ω v₀ v S
  duhamel : ∀ v a, Solution Ω χ α v₀ v → PositiveTime Ω v a → EnergyDuhamel Ω v₀ v S
  time : ∀ v, Solution Ω χ α v₀ v → Bounded Ω v → TimeControl Ω v
  cutoff : CutoffGradient Ω χ

structure RescalingInputs (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field)
    (S : ℝ → Field → Field) : Prop where
  dense : DenseStreams
  point : PointTests
  localGN : BallInterpolation
  spatial : SpatialRellich
  limit : ∀ v a, Solution Ω χ α v₀ v → EnergyConclusions Ω v₀ v a S → LimitPassage Ω v α

variable {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field} {v a : PathField}
    {S P : ℝ → Field → Field}

theorem profile_results (hf : energySpace Ω v₀)
    (he : ExteriorInputs Ω χ α v₀ S P) (hs : Solution Ω χ α v₀ v)
    (ha : PositiveTime Ω v a) : EnergyConclusions Ω v₀ v a S :=
  energy_conclusions hs ha.strong hf he.spectral ha.absolute ha.test
    (he.frozen _ _ hs ha) (he.dual _ _ hs ha)

theorem decay_from_plane (ho : IsOpen Ω) (he : ExteriorInputs Ω χ α v₀ S P)
    (hr : RescalingInputs Ω χ α v₀ S) (hu : PlaneUniqueness)
    (hs : Solution Ω χ α v₀ v) (h : EnergyConclusions Ω v₀ v a S) : FourthDecay Ω v := by
  have h4 : ∀ t ≥ 1, MemLp (v t) 4 (volume.restrict Ω) := by
    obtain ⟨_,_,hI⟩ := he.interpolation 4 (by norm_num)
    intro t ht
    have hm := (hI _ (h.regular.1 t (by linarith))).1
    norm_num at hm
    exact hm
  exact fourth_decay_of_limits h4 (local_interpolation_of_bounded ho hr.localGN h.regular.1 h4 h.bounded)
    (compactness_of_control ho h.bounded h.regular.1 (he.time _ hs h.bounded) hr.spatial)
    (hr.limit _ _ hs h) (away_density (tests_of_streams hr.dense) hr.point) h.decay h.low hu

/-- Theorem 1.1 given the explicitly listed analytic steps and Proposition 4.1.
No restriction is placed on the circulation or size of the initial energy. -/
theorem main_of_plane (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (he : ExteriorInputs Ω χ α v₀ S P) (hr : RescalingInputs Ω χ α v₀ S)
    (hu : PlaneUniqueness) : MainClaim Ω χ α v₀ := by
  obtain ⟨v,hv⟩ := he.existence _ hf
  obtain ⟨a,ha⟩ := he.regularization _ hv
  have h := profile_results hf he hv ha
  have h4 := decay_from_plane ho.isOpen he hr hu hv h
  obtain ⟨C,hC,hi⟩ := gradient_inequality h.profiles ha.test
  obtain ⟨hv0,hg0⟩ := perturbation_decay h hC hi h4 (he.duhamel _ _ hv ha)
  have hlim := full_vortex_limit (α := α) ho.isOpen hχ ha.strong.1 he.interpolation
    he.cutoff hv0 hg0
  refine ⟨⟨v,hv⟩,?_⟩
  intro w hw
  have hwv := uniqueness_of_test hv hw (he.comparison _ _ hv hw)
  exact convergence_congr ho.isOpen (fun t ht => (hwv t ht).symm) hlim

end ExteriorFlow
