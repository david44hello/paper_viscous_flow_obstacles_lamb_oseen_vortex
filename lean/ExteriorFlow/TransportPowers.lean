-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.HeatBootstrap
public import ExteriorFlow.Transport

/-! # The scalar heat equation gives the integrable and bounded endpoints -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

variable {U V : PathField} {W : Vorticity} {β : ℝ}

private theorem holder_of_sum {p q r : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (h : recip p + recip q = recip r) : ENNReal.HolderTriple p q r := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  exact h

private theorem transport_middle (hh : GaussianOperators)
    (he : ScalarHeat W (physicalFlux W U)) (ht : InitialConvolution β W)
    (hw : LpPower 2 (-(1:ℝ)/2) W) (hu : LpPower 4 (-(1:ℝ)/4) U) :
    LpPower (4/3) (-(1:ℝ)/4) W := by
  have hhld : ENNReal.HolderTriple 2 4 (4/3) :=
    holder_of_sum (by norm_num) (by norm_num) (by apply ENNReal.div_pos <;> norm_num) (by norm_num [recip])
  have hf : LpPower (4/3) (-(3:ℝ)/4) (physicalFlux W U) := by
    unfold physicalFlux
    convert hw.transport hu hhld using 1
    norm_num
  have h1 : (1:ℝ≥0∞) ≤ 4/3 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have h := heat_gain hh he hw ht h1 le_rfl (by finiteness) (by norm_num [kernelPower,recip])
    (by norm_num) hf (by norm_num [kernelPower,recip])
  rwa [show recip (4/3) - 1 = -(1:ℝ)/4 by norm_num [recip]] at h

private theorem transport_four (hh : GaussianOperators)
    (he : ScalarHeat W (physicalFlux W U)) (ht : InitialConvolution β W)
    (hw : LpPower 2 (-(1:ℝ)/2) W) (hu : LpPower 8 (-(3:ℝ)/8) U) :
    LpPower 4 (-(3:ℝ)/4) W := by
  have hhld : ENNReal.HolderTriple 2 8 (8/5) :=
    holder_of_sum (by norm_num) (by norm_num) (by apply ENNReal.div_pos <;> norm_num) (by norm_num [recip])
  have hf : LpPower (8/5) (-(7:ℝ)/8) (physicalFlux W U) := by
    unfold physicalFlux
    convert hw.transport hu hhld using 1
    norm_num
  have h1 : (1:ℝ≥0∞) ≤ 8/5 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have h2 : (8:ℝ≥0∞)/5 ≤ 4 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have h := heat_gain hh he hw ht h1 h2 (by finiteness) (by norm_num [kernelPower,recip])
    (by norm_num) hf (by norm_num [kernelPower,recip])
  rwa [show recip 4 - 1 = -(3:ℝ)/4 by norm_num [recip]] at h

theorem transport_one (hw : LpPower 2 (-(1:ℝ)/2) W)
    (hm : LpPower (4/3) (-(1:ℝ)/4) W)
    (hv : LpPower 2 0 V) (hb : LpPower 4 (-(1:ℝ)/4) U) :
    LpPower 1 (-(1:ℝ)/2) (physicalFlux W (U+V)) := by
  have he : physicalFlux W (U+V) = physicalFlux W U + physicalFlux W V := by
    funext t x
    simp [physicalFlux, smul_add]
  rw [he]
  have h1 : ENNReal.HolderTriple (4/3) 4 1 :=
    holder_of_sum (by apply ENNReal.div_pos <;> norm_num) (by norm_num) (by norm_num) (by norm_num [recip])
  have h2 : ENNReal.HolderTriple 2 2 1 :=
    holder_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [recip])
  apply LpPower.add _ _ le_rfl
  · unfold physicalFlux
    convert hm.transport hb h1 using 1
    norm_num
  · have h := hw.transport hv h2
    rw [add_zero] at h
    exact h

theorem transport_endpoints (hh : GaussianOperators)
    (he : ScalarHeat W (physicalFlux W (U+V))) (ht : InitialConvolution β W)
    (hw : LpPower 2 (-(1:ℝ)/2) W) (hv : LpPower 2 0 V)
    (hb : LpPower 4 (-(1:ℝ)/4) U)
    (hu : LpPower 4 (-(1:ℝ)/4) (U+V)) (hu' : LpPower 8 (-(3:ℝ)/8) (U+V)) :
    UniformL1 W ∧ VorticityTransport W (U+V) := by
  have hm := transport_middle hh he ht hw hu
  have hf := transport_one hw hm hv hb
  have hone := heat_gain hh he hw ht le_rfl le_rfl (by finiteness) (by norm_num [kernelPower,recip])
    (by norm_num) hf (by norm_num [kernelPower,recip])
  rw [show recip 1 - 1 = 0 by norm_num [recip]] at hone
  have hfour := transport_four hh he ht hw hu'
  have htop : LpPower (8/3) (-(9:ℝ)/8) (physicalFlux W (U+V)) := by
    have h : ENNReal.HolderTriple 4 8 (8/3) :=
      holder_of_sum (by norm_num) (by norm_num) (by apply ENNReal.div_pos <;> norm_num) (by norm_num [recip])
    unfold physicalFlux
    convert hfour.transport hu' h using 1
    norm_num
  have ht' := fun t (h : 0 < t) => heat_top hh he hw htop h
  refine ⟨unif_one_of_power hone, fun t h => ⟨hone.finite h,ht' t h⟩,?_,?_,?_⟩
  · exact forced_continuity (p := 1) hh he hw le_rfl le_rfl (by norm_num [kernelPower,recip]) hf
      (fun _ h => hone.finite h)
  · exact forced_continuity (p := 8/3) hh he hw
      (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num)
      le_top (by norm_num [kernelPower,recip]) htop ht'
  · exact hh.formula W _ _ _ he hw le_rfl hf

end ExteriorFlow
