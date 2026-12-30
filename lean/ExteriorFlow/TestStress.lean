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
public import ExteriorFlow.Pairing
public import ExteriorFlow.ProjectionPair
public import ExteriorFlow.FormTools
public import ExteriorFlow.SquareSub
public import ExteriorFlow.CompactJac
public import ExteriorFlow.WeakDrive
public import ExteriorFlow.WeakPair
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.TestPairing
public import ExteriorFlow.TruncatedJac
public import ExteriorFlow.Stress
public import ExteriorFlow.QuadraticTime
public import ExteriorFlow.FromFields
public import ExteriorFlow.L4Time
public import ExteriorFlow.FormSub
public import ExteriorFlow.EnergyPathSub
public import ExteriorFlow.Averages
public import ExteriorFlow.AveragingEstimate
public import ExteriorFlow.Drift
public import ExteriorFlow.LastCrossing
public import ExteriorFlow.Uniform
public import ExteriorFlow.Frequency
public import ExteriorFlow.Spectral
public import ExteriorFlow.Gronwall
public import ExteriorFlow.Frozen
public import ExteriorFlow.Smoothing
public import ExteriorFlow.EnergyChain
public import ExteriorFlow.LowModes
public import ExteriorFlow.Projection
public import ExteriorFlow.DSBound
public import ExteriorFlow.StressBound
public import ExteriorFlow.Deductions
public import ExteriorFlow.Variation
public import ExteriorFlow.GradientDecay
public import ExteriorFlow.Convolution
public import ExteriorFlow.CutoffLimit
public import ExteriorFlow.Endgame
public import ExteriorFlow.VortexBound
public import ExteriorFlow.LpCorrection
public import ExteriorFlow.GradientCorrection
public import ExteriorFlow.Transfer
public import ExteriorFlow.Conclusion
public import ExteriorFlow.VortexGradient
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.CutoffPoint
public import ExteriorFlow.Cutoff
public import ExteriorFlow.Existence
public import ExteriorFlow.Elementary
public import ExteriorFlow.FreezeGradient
public import ExteriorFlow.EnergySetup
public import ExteriorFlow.TensorPairing
public import ExteriorFlow.FrozenLaw
public import ExteriorFlow.Convection
public import ExteriorFlow.EnergySkew
public import ExteriorFlow.Difference
public import ExteriorFlow.Stationary
public import ExteriorFlow.FluxDecomp
public import ExteriorFlow.TestForm
public import ExteriorFlow.Perturbation

/-! # The strong source paired with a compact test after integration by parts -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma force_field_smul (Ω : Region) (c : ℝ) (f g : Field) :
    dotIntegral Ω (c • f) g = c * dotIntegral Ω f g := by
  simp only [dotIntegral, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

theorem force_identity {Ω : Region} {v : PathField} {χ : Plane → ℝ} {α A r : ℝ}
    (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    (hs : StationaryBackground Ω χ) (hp : TransportByParts Ω)
    (hl : Ladyzhenskaya Ω) (hr : 0 < r) (hx : formSpace Ω (v r))
    {φ : Field} (hφ : test Ω φ) :
    forcePair Ω (flux χ α v) (vortexForce χ α) r φ =
      -advectionTest Ω φ (v r) (grad Ω (v r)) +
        α * (-advectionTest Ω φ (truncated χ r) (grad Ω (v r)) -
          advectionTest Ω φ (v r) (jac (truncated χ r)) + dotIntegral Ω (remainder χ r) φ) := by
  have htest : formSpace Ω φ := by
    exact (test_formSpace ho hφ).1
  have hJφ := grad_of_exists htest.2.1
  have hjac : jac φ =ᵐ[volume.restrict Ω] grad Ω φ :=
    weakJac_unique ho (compact_weakJac hφ.1 hφ.2.1) hJφ
  obtain ⟨_, _, hfour⟩ := hl
  have hφ4 := (hfour φ htest).1
  have hv4 := (hfour (v r) hx).1
  have hb4 := (ha.local_fourth r hr.le).1
  have hJv := grad_of_exists hx.2.1
  have hJb := smooth_weakJac (smooth_truncated hχ hr.le) (ha.gradient r hr.le).1
  have hvv := mixed_mem hv4 hv4
  have hbv := mixed_mem hb4 hv4
  have hvb := mixed_mem hv4 hb4
  have hcross : MemLp
      (α • (mixed (truncated χ r) (v r) + mixed (v r) (truncated χ r)))
      2 (volume.restrict Ω) :=
    (hbv.add hvb).const_smul α
  have hvv_pair := hp φ (v r) (v r) (grad Ω (v r))
    htest hφ4 hx.1.2 hv4 hv4 hJv
  have hbv_pair := hp φ (v r) (truncated χ r) (jac (truncated χ r))
    htest hφ4 hx.1.2 hv4 hb4 hJb
  have hvb_pair := hp φ (truncated χ r) (v r) (grad Ω (v r))
    htest hφ4 (hs r hr.le).1 hb4 hv4 hJv
  change dotIntegral Ω
      (mixed (v r) (v r) +
        α • (mixed (truncated χ r) (v r) + mixed (v r) (truncated χ r)))
      (jac φ) + dotIntegral Ω (α • remainder χ r) φ = _
  rw [form_ae_right _ hjac, form_add_left hvv hcross hJφ.1,
    form_smul_left, form_add_left hbv hvb hJφ.1,
    hvv_pair, hbv_pair, hvb_pair, force_field_smul]
  unfold advectionTest mixed
  ring

end ExteriorFlow
