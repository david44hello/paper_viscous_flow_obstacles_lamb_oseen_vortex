-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.NoSlip
public import ExteriorFlow.CurlTrace

/-! # Cutting off a scalar primitive outside the support of its gradient -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private def streamPoint (a b : ℝ) : Plane :=
  a • basis 0 + b • basis 1

private theorem streamPoint_fst (a b : ℝ) : streamPoint a b 0 = a := by
  change a * 1 + b * 0 = a
  simp

private theorem streamPoint_snd (a b : ℝ) : streamPoint a b 1 = b := by
  change a * 0 + b * 1 = b
  simp

private theorem streamPoint_eta (x : Plane) : streamPoint (x 0) (x 1) = x := by
  ext i
  fin_cases i
  · exact streamPoint_fst _ _
  · exact streamPoint_snd _ _

private theorem stream_line_const {Φ : Plane → ℝ} (hd : Differentiable ℝ Φ)
    {γ : ℝ → Plane} {v : Plane}
    (hγ : ∀ t, HasDerivAt γ v t)
    (hz : ∀ t, fderiv ℝ Φ (γ t) v = 0) (s t : ℝ) :
    Φ (γ s) = Φ (γ t) := by
  have h : ∀ u, HasDerivAt (Φ ∘ γ) 0 u := by
    intro u
    have hcomp := (hd (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ u)
    rw [hz u] at hcomp
    exact hcomp
  exact is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) s t

theorem compact_stream_of_smooth {ψ : Field} (hp : test univ ψ)
    {Φ : Plane → ℝ} (hs : ContDiff ℝ ∞ Φ) (he : perpTest Φ = ψ) :
    ∃ f, scalarTest univ f ∧ perpTest f = ψ := by
  have hd : Differentiable ℝ Φ := hs.differentiable (by simp)
  have hc : IsCompact (tsupport ψ) := hp.2.1
  have hcoord (i : Fin 2) : Continuous (fun x : Plane => x i) := by
    fun_prop
  let K : Set ℝ :=
    ((fun x : Plane => x 0) '' tsupport ψ) ∪
    ((fun x : Plane => x 1) '' tsupport ψ)
  have hK : IsCompact K :=
    (hc.image (hcoord 0)).union (hc.image (hcoord 1))
  obtain ⟨m, hm⟩ := hK.bddAbove
  obtain ⟨r, hr⟩ := exists_gt m
  have hout : r ∉ K := fun h => (not_le_of_gt hr) (hm h)
  have hzero (a b : ℝ) (hab : a ∉ K ∨ b ∉ K) :
      partialAt 0 Φ (streamPoint a b) = 0 ∧
      partialAt 1 Φ (streamPoint a b) = 0 := by
    have hv : perpTest Φ (streamPoint a b) = 0 := by
      rw [he]
      by_contra hn
      have hmem : streamPoint a b ∈ tsupport ψ :=
        subset_closure (show streamPoint a b ∈ Function.support ψ from hn)
      rcases hab with ha | hb
      · exact ha (Or.inl ⟨streamPoint a b, hmem, streamPoint_fst a b⟩)
      · exact hb (Or.inr ⟨streamPoint a b, hmem, streamPoint_snd a b⟩)
    have hv₀ : -partialAt 1 Φ (streamPoint a b) = 0 :=
      congrArg (fun y : Plane => y 0) hv
    have hv₁ : partialAt 0 Φ (streamPoint a b) = 0 :=
      congrArg (fun y : Plane => y 1) hv
    exact ⟨hv₁, neg_eq_zero.mp hv₀⟩
  have hsmul (v : Plane) (u : ℝ) :
      HasDerivAt (fun t : ℝ => t • v) v u := by
    have h := (hasDerivAt_id' u).smul (hasDerivAt_const u v)
    simp only [smul_zero, one_smul, zero_add] at h
    exact h
  have hhorizontal (b : ℝ) (hb : b ∉ K) (s t : ℝ) :
      Φ (streamPoint s b) = Φ (streamPoint t b) := by
    refine stream_line_const hd (γ := fun u => streamPoint u b)
      (v := basis 0) ?_ ?_ s t
    · intro u
      exact (hsmul (basis 0) u).add_const (b • basis 1)
    · intro u
      exact (hzero u b (Or.inr hb)).1
  have hvertical (a : ℝ) (ha : a ∉ K) (s t : ℝ) :
      Φ (streamPoint a s) = Φ (streamPoint a t) := by
    refine stream_line_const hd (γ := fun u => streamPoint a u)
      (v := basis 1) ?_ ?_ s t
    · intro u
      exact (hsmul (basis 1) u).const_add (a • basis 0)
    · intro u
      exact (hzero a u (Or.inl ha)).2
  have hbox :
      IsCompact ((fun p : ℝ × ℝ => streamPoint p.1 p.2) '' (K ×ˢ K)) := by
    apply (hK.prod hK).image
    unfold streamPoint
    fun_prop
  refine ⟨fun x => Φ x - Φ (streamPoint r r),
    ⟨hs.sub contDiff_const, ?_, subset_univ _⟩, ?_⟩
  · change IsCompact (closure (Function.support
      (fun x => Φ x - Φ (streamPoint r r))))
    refine hbox.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hbox.isClosed)
    intro x hx
    change Φ x - Φ (streamPoint r r) ≠ 0 at hx
    refine ⟨(x 0, x 1), ?_, streamPoint_eta x⟩
    change x 0 ∈ K ∧ x 1 ∈ K
    constructor
    · by_contra h
      apply hx
      apply sub_eq_zero.mpr
      calc
        Φ x = Φ (streamPoint (x 0) (x 1)) :=
          congrArg Φ (streamPoint_eta x).symm
        _ = Φ (streamPoint (x 0) r) := hvertical (x 0) h (x 1) r
        _ = Φ (streamPoint r r) := hhorizontal r hout (x 0) r
    · by_contra h
      apply hx
      apply sub_eq_zero.mpr
      calc
        Φ x = Φ (streamPoint (x 0) (x 1)) :=
          congrArg Φ (streamPoint_eta x).symm
        _ = Φ (streamPoint r (x 1)) := hhorizontal (x 1) h (x 0) r
        _ = Φ (streamPoint r r) := hvertical r hout (x 1) r
  · rw [← he]
    funext x
    have hD : fderiv ℝ (fun y => Φ y - Φ (streamPoint r r)) x =
        fderiv ℝ Φ x :=
      ((hd x).hasFDerivAt.sub_const (Φ (streamPoint r r))).fderiv
    simp only [perpTest, partialAt, hD]

end ExteriorFlow
