-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.NoSlip
public import ExteriorFlow.CompactJac

/-! # Solenoidality and the no-slip condition for a difference of truncated vortices -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

theorem background_form {Ω : Region} {χ : Plane → ℝ} (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hd : MemLp (truncated χ s - truncated χ t) 2 (volume.restrict Ω))
    (hj : MemLp (jac (truncated χ s - truncated χ t)) 2 (volume.restrict Ω))
    (hsol : solenoidal Ω (truncated χ s - truncated χ t)) :
    formSpace Ω (truncated χ s - truncated χ t) := by
  let f : Field := truncated χ s - truncated χ t
  have hθs : ContDiff ℝ ∞ (theta s) :=
    smooth_oseen (1 + s) (by linarith)
  have hθt : ContDiff ℝ ∞ (theta t) :=
    smooth_oseen (1 + t) (by linarith)
  have hf : ContDiff ℝ ∞ f :=
    (hχ.smooth.smul hθs).sub (hχ.smooth.smul hθt)
  have hzero : ∀ x ∉ Ω, f x = 0 ∧ jac f x = 0 := by
    obtain ⟨R, _, hR, hχ0, _⟩ := hχ.radii
    intro x hx
    have hball : x ∈ Metric.ball (0 : Plane) R := hR hx
    have heq : f =ᶠ[𝓝 x] fun _ => (0 : Plane) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
      have hy' : ‖y‖ < R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hy
      simp [f, truncated, hχ0 y hy'.le]
    refine ⟨heq.eq_of_nhds, ?_⟩
    have hdf : fderiv ℝ f x = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) heq]
      simp
    ext ij
    simp [jac, hdf]
  have hif : Ω.indicator f = f := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx, (hzero x hx).1]
  have hij : Ω.indicator (jac f) = jac f := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx (jac f)
    · rw [Set.indicator_of_notMem hx, (hzero x hx).2]
  have hw : weakJac Ω f (jac f) := smooth_weakJac hf hj
  have hex : ∃ G, weakJac Ω f G := ⟨jac f, hw⟩
  have hjuniv : MemLp (jac f) 2 (volume.restrict (univ : Region)) := by
    rw [Measure.restrict_univ]
    have hm : MemLp (Ω.indicator (jac f)) 2 volume :=
      (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 hj
    rwa [hij] at hm
  have hwuniv : weakJac univ f (jac f) := smooth_weakJac hf hjuniv
  have hgrad : grad Ω f =ᵐ[volume.restrict Ω] jac f :=
    weakJac_unique ho (grad_of_exists hex) hw
  have hgrad' : ∀ᵐ x ∂volume, x ∈ Ω → grad Ω f x = jac f x :=
    (ae_restrict_iff' ho.measurableSet).mp hgrad
  have hig : Ω.indicator (grad Ω f) =ᵐ[volume.restrict (univ : Region)] jac f := by
    rw [Measure.restrict_univ, ← hij]
    filter_upwards [hgrad'] with x hx
    by_cases hmem : x ∈ Ω
    · simp only [Set.indicator_of_mem hmem, hx hmem]
    · simp only [Set.indicator_of_notMem hmem]
  have higrad : MemLp (Ω.indicator (grad Ω f)) 2
      (volume.restrict (univ : Region)) := by
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2
      (grad_of_exists hex).1
  change formSpace Ω f
  refine ⟨⟨hd, hsol⟩, hex, ?_⟩
  rw [hif]
  refine ⟨higrad, ?_⟩
  intro φ hφ i j
  rw [hwuniv.2 φ hφ i j]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hig] with x hx
  simp only [hx]

end ExteriorFlow
