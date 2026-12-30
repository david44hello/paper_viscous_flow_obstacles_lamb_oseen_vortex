-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Forcing
public import ExteriorFlow.LinearStokes
public import ExteriorFlow.LocalStokes
public import ExteriorFlow.StrongLinear
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Transfer

/-! # Transferring positive-time form continuity between representatives -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem gm_weakJac_congr {Ω : Region} {u v : Field}
    {A B : Plane → Matrix2}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (hAB : A =ᵐ[volume.restrict Ω] B)
    (ha : weakJac Ω u A) :
    weakJac Ω v B := by
  refine ⟨(memLp_congr_ae hAB).mp ha.1, ?_⟩
  intro φ hφ i j
  calc
    (∫ x in Ω, v x i * partialAt j φ x) =
        ∫ x in Ω, u x i * partialAt j φ x := by
      apply integral_congr_ae
      filter_upwards [huv] with x hx
      exact congrArg (fun z : Plane => z i * partialAt j φ x) hx.symm
    _ = -(∫ x in Ω, A x (i,j) * φ x) := ha.2 φ hφ i j
    _ = -(∫ x in Ω, B x (i,j) * φ x) := by
      apply congrArg (fun a : ℝ => -a)
      apply integral_congr_ae
      filter_upwards [hAB] with x hx
      exact congrArg (fun z : Matrix2 => z (i,j) * φ x) hx

private theorem gm_indicator_congr {E : Type} [Zero E]
    {Ω : Region} (ho : IsOpen Ω) {f g : Plane → E}
    (hfg : f =ᵐ[volume.restrict Ω] g) :
    Ω.indicator f =ᵐ[volume.restrict univ] Ω.indicator g := by
  rw [Measure.restrict_univ]
  have he : ∀ᵐ x ∂(volume : Measure Plane), x ∈ Ω → f x = g x :=
    (ae_restrict_iff' ho.measurableSet).mp hfg
  filter_upwards [he] with x hx
  by_cases hm : x ∈ Ω
  · simp [Set.indicator, hm, hx hm]
  · simp [Set.indicator, hm]

private theorem gm_inL2_congr {Ω : Region} {A B : Plane → Matrix2}
    (ha : MemLp A 2 (volume.restrict Ω))
    (hb : MemLp B 2 (volume.restrict Ω))
    (hab : A =ᵐ[volume.restrict Ω] B) :
    inL2 Ω A = inL2 Ω B := by
  unfold inL2
  rw [dite_eq_left ha, dite_eq_left hb]
  apply MemLp.toLp_congr
  exact hab

private theorem gm_form_transfer {Ω : Region} (ho : IsOpen Ω)
    {u v : Field} (hu : formSpace Ω u) (hv : energySpace Ω v)
    (huv : u =ᵐ[volume.restrict Ω] v) :
    formSpace Ω v ∧
      inL2 Ω (grad Ω v) = inL2 Ω (grad Ω u) := by
  have ha : weakJac Ω u (grad Ω u) := grad_of_exists hu.2.1
  have ha' : weakJac Ω v (grad Ω u) :=
    gm_weakJac_congr huv (Eventually.of_forall fun _ => rfl) ha
  have hex : ∃ G, weakJac Ω v G := ⟨grad Ω u, ha'⟩
  have hb : weakJac Ω v (grad Ω v) := grad_of_exists hex
  have hg : grad Ω u =ᵐ[volume.restrict Ω] grad Ω v :=
    weakJac_unique ho ha' hb
  refine ⟨⟨hv, hex, ?_⟩, ?_⟩
  · exact gm_weakJac_congr (gm_indicator_congr ho huv)
      (gm_indicator_congr ho hg) hu.2.2
  · exact gm_inL2_congr hb.1 ha.1 hg.symm

theorem transfer_form_continuity {Ω : Region} (ho : IsOpen Ω)
    {v w : PathField} (hf : ∀ r ≥ 0, energySpace Ω (w r))
    (he : SameFlow Ω (Ici 0) v w) (hv : FormContinuous Ω v) :
    FormContinuous Ω w := by
  have hpos : ∀ r > 0, formSpace Ω (w r) ∧
      inL2 Ω (grad Ω (w r)) = inL2 Ω (grad Ω (v r)) := by
    intro r hr
    exact gm_form_transfer ho (hv.1 r hr) (hf r hr.le) (he r hr.le)
  refine ⟨fun r hr => (hpos r hr).1, ?_⟩
  apply hv.2.congr
  intro r hr
  exact (hpos r hr).2

end ExteriorFlow
