-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements

/-! # Invariance of convergence under equality of representatives -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem weakJac_transfer {Ω : Region} {u v : Field} {G : Plane → Matrix2}
    (huv : u =ᵐ[volume.restrict Ω] v) (hG : weakJac Ω u G) :
    weakJac Ω v G := by
  refine ⟨hG.1, ?_⟩
  intro φ hφ i j
  refine Eq.trans ?_ (hG.2 φ hφ i j)
  apply integral_congr_ae
  filter_upwards [huv] with x hx
  simp only [hx]

private theorem size_transfer {E : Type} [NormedAddCommGroup E] {Ω : Region}
    (p : ℝ) {f g : Plane → E} (hfg : f =ᵐ[volume.restrict Ω] g) :
    size Ω p f = size Ω p g := by
  have hm : AEStronglyMeasurable f (volume.restrict Ω) ↔
      AEStronglyMeasurable g (volume.restrict Ω) :=
    ⟨fun hf => hf.congr hfg, fun hg => hg.congr hfg.symm⟩
  simp only [size, lpNorm, eLpNorm_congr_ae hfg]

theorem convergence_congr {Ω : Region} (ho : IsOpen Ω) {χ : Plane → ℝ}
    {v w : PathField} {α : ℝ} (hs : SameFlow Ω (Ici 0) v w)
    (h : Converges Ω α (velocity χ α v)) :
    Converges Ω α (velocity χ α w) := by
  have he : ∀ t : ℝ, 1 ≤ t →
      err α (velocity χ α v) t =ᵐ[volume.restrict Ω] err α (velocity χ α w) t := by
    intro t ht
    have ht0 : t ∈ Ici (0 : ℝ) := le_trans zero_le_one ht
    filter_upwards [hs t ht0] with x hx
    simp only [err, velocity, Pi.sub_apply, Pi.add_apply, hx]
  have hw : ∀ t : ℝ, 1 ≤ t →
      ∃ G, weakJac Ω (err α (velocity χ α w) t) G := by
    intro t ht
    obtain ⟨G, hG⟩ := (h.1 t ht).1
    exact ⟨G, weakJac_transfer (he t ht) hG⟩
  have hg : ∀ t : ℝ, 1 ≤ t →
      grad Ω (err α (velocity χ α v) t) =ᵐ[volume.restrict Ω]
        grad Ω (err α (velocity χ α w) t) := by
    intro t ht
    exact weakJac_unique ho
      (weakJac_transfer (he t ht) (grad_of_exists (h.1 t ht).1))
      (grad_of_exists (hw t ht))
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hw t ht, ?_⟩
    intro p hp
    exact (memLp_congr_ae (he t ht)).mp ((h.1 t ht).2 p hp)
  · apply h.2.1.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [size_transfer 2 (he t ht), size_transfer 2 (hg t ht)]
  · intro p hp
    apply (h.2.2 p hp).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [size_transfer p (he t ht)]

end ExteriorFlow
