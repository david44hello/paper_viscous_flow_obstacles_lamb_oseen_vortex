-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.TransportGradient
public import ExteriorFlow.Extraction
public import ExteriorFlow.NoSlip

/-! # Uniform spatial bounds and distances after parabolic rescaling -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {v : PathField} {T t s K : ℝ}

theorem rescaled_space (ho : MeasurableSet Ω) (hT : 0 < T)
    (h : energySpace Ω (v (T*t))) (z : Plane) :
    energySpace univ (rescaled Ω v T z t) ∧
    size univ 2 (rescaled Ω v T z t) = size Ω 2 (v (T*t)) := by
  have he := zero_extension ho h
  have hr := Real.sqrt_pos.mpr hT
  have hI := he.1
  rw [Measure.restrict_univ] at hI
  obtain ⟨hi,hq⟩ := stretch_l2 hr z hI
  exact ⟨⟨by rw [Measure.restrict_univ]; exact hi,zoom_solenoidal hr z he.2⟩,
    hq.trans (extension_norm ho h.1)⟩

theorem rescaled_gradient (ho : MeasurableSet Ω) (hT : 0 < T)
    (h : formSpace Ω (v (T*t))) (z : Plane) :
    (∃ G, weakJac univ (rescaled Ω v T z t) G) ∧
    size univ 2 (grad univ (rescaled Ω v T z t)) =
      Real.sqrt T * size Ω 2 (grad Ω (v (T*t))) := by
  have hr := Real.sqrt_pos.mpr hT
  have hw := zoom_jac hr z h.2.2
  have he := weakJac_unique isOpen_univ (grad_of_exists ⟨_,hw⟩) hw
  have hi := h.2.2.1
  rw [Measure.restrict_univ] at hi
  have hsize := (stretch_l2 hr z hi).2.trans (extension_norm ho (grad_of_exists h.2.1).1)
  refine ⟨⟨_,hw⟩,?_⟩
  change size univ 2 (grad univ (zoomField (Real.sqrt T) z (Ω.indicator (v (T*t))))) = _
  unfold size
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm, lpNorm_const_smul,
    coe_nnNorm,Real.norm_eq_abs,abs_of_pos hr]
  exact congrArg (fun a => Real.sqrt T * a) hsize

theorem rescaled_distance (ho : MeasurableSet Ω) (hT : 0 < T)
    (hs : energySpace Ω (v (T*s))) (ht : energySpace Ω (v (T*t))) (z : Plane) :
    l2dist univ (rescaled Ω v T z s) (rescaled Ω v T z t) =
      l2dist Ω (v (T*s)) (v (T*t)) := by
  let d := v (T*s) - v (T*t)
  have hd : MemLp d 2 (volume.restrict Ω) := hs.1.sub ht.1
  have hi := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hd
  have he : rescaled Ω v T z s - rescaled Ω v T z t =
      zoomField (Real.sqrt T) z (Ω.indicator d) := by
    funext x
    by_cases h : Real.sqrt T • (x + z) ∈ Ω
    · simp only [rescaled, zoomField, stretch, d, Pi.sub_apply, indicator_of_mem h, smul_sub]
    · simp only [rescaled, zoomField, stretch, d, Pi.sub_apply, indicator_of_notMem h, smul_zero, sub_zero]
  rw [l2dist,he]
  exact (stretch_l2 (Real.sqrt_pos.mpr hT) z hi).2.trans (extension_norm ho hd)

theorem spatial_bounds (ho : MeasurableSet Ω) (ht : 0 < t) (hT : 0 < T)
    (htu : 1 ≤ T*t) (hx : formSpace Ω (v (T*t))) (z : Plane)
    (hK : 0 < K) (hv : ∀ r ≥ 0, size Ω 2 (v r) ≤ K)
    (hy : ∀ r ≥ 1, r * enstrophy Ω v r ≤ K) :
    SpatialBounds (rescaled Ω v T z t) (K + Real.sqrt K) ((K + Real.sqrt K) / Real.sqrt t) := by
  obtain ⟨h₁,h₂⟩ := rescaled_space ho hT hx.1 z
  obtain ⟨h₃,h₄⟩ := rescaled_gradient ho hT hx z
  refine ⟨h₁,h₃,h₂.le.trans ((hv _ (by positivity)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))),?_⟩
  rw [h₄,le_div_iff₀ (Real.sqrt_pos.mpr ht)]
  refine le_trans ?_ (le_add_of_nonneg_left hK.le)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,mul_pow,Real.sq_sqrt hT.le,Real.sq_sqrt ht.le]
  have he := hy (T*t) htu
  unfold enstrophy at he
  linarith only [he]

end ExteriorFlow
