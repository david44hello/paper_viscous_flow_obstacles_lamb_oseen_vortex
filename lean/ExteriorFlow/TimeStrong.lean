-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing

/-! # The regular orbit is continuous in the form norm away from zero -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem gradient_continuous {Ω : Region} {v a : PathField}
    (hr : StrongRegularity Ω v a) :
    ContinuousOn (fun t => inL2 Ω (grad Ω (v t))) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hl : t / 2 < t := half_lt_self ht
  have hu : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  have hc := (hr.2.2 (t / 2) (half_pos ht) (t + 1) (hl.trans hu)).1
  exact (hc.continuousAt (Icc_mem_nhds hl hu)).continuousWithinAt

theorem strong_grad_norm_continuous {Ω : Region} {v a : PathField}
    (hr : StrongRegularity Ω v a) :
    ContinuousOn (fun t => size Ω 2 (grad Ω (v t))) (Ioi 0) := by
  refine (gradient_continuous hr).norm.congr ?_
  intro t ht
  have hm : MemLp (grad Ω (v t)) 2 (volume.restrict Ω) :=
    (grad_of_exists (hr.1 t ht).2.1).1
  simp only [inL2, dite_eq_left hm, norm_toLp_eq_size hm]

end ExteriorFlow
