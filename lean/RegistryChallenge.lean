-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

/-! # Planar viscous flow in an exterior domain

The four statements at the end group all eight numbered results by their
analytic inputs. This file supplies the independent comparison targets.
The proofs are in the library imported by RegistrySolution.
-/

@[expose] public section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev Field := Plane → Plane

abbrev PathField := ℝ → Field

abbrev Region := Set Plane

open scoped ContDiff in
/-- A connected open domain with nonempty compact complement and smooth boundary. -/
structure Exterior (Ω : Region) : Prop where
  connected : IsConnected Ω
  isOpen : IsOpen Ω
  obstacles : IsCompact Ωᶜ
  nonempty : (Ωᶜ).Nonempty
  boundary : ∀ x ∈ frontier Ω, ∃ U ∈ 𝓝 x, ∃ f : Plane → ℝ,
    ContDiffOn ℝ ∞ f U ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
      ∀ y ∈ U, y ∈ Ω ↔ 0 < f y

open scoped ContDiff in
/-- A smooth radial function into [0,1], zero through R and one from 2R.
Here R ≥ 1 and the open ball of radius R contains the complement. -/
structure Cutoff (Ω : Region) (χ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  radial : ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y
  range : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  radii : ∃ R : ℝ, 1 ≤ R ∧ Ωᶜ ⊆ Metric.ball 0 R ∧
    (∀ x, ‖x‖ ≤ R → χ x = 0) ∧ (∀ x, 2*R ≤ ‖x‖ → χ x = 1)

open scoped ContDiff in
def scalarTest (Ω : Region) (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def basis (i : Fin 2) : Plane := EuclideanSpace.single i (1 : ℝ)

def partialAt (i : Fin 2) (φ : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ φ x (basis i)

/-- Divergence-free zero extension encodes zero normal trace. -/
def solenoidal (Ω : Region) (u : Field) : Prop :=
  ∀ φ, scalarTest univ φ →
    (∫ x in Ω, ∑ i, u x i * partialAt i φ x) = 0

def energySpace (Ω : Region) (u : Field) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ solenoidal Ω u

def inL2 {E : Type} [NormedAddCommGroup E] (Ω : Region) (f : Plane → E) :
    Lp E 2 (volume.restrict Ω) := by
  classical
  exact if h : MemLp f 2 (volume.restrict Ω) then h.toLp f else 0

abbrev Matrix2 := EuclideanSpace ℝ (Fin 2 × Fin 2)

def weakJac (Ω : Region) (u : Field) (G : Plane → Matrix2) : Prop :=
  MemLp G 2 (volume.restrict Ω) ∧ ∀ φ, scalarTest Ω φ → ∀ i j : Fin 2,
    (∫ x in Ω, u x i * partialAt j φ x) = -(∫ x in Ω, G x (i,j) * φ x)

/-- Choose a weak Jacobian when one exists, and zero otherwise. Gradient estimates require existence. -/
def grad (Ω : Region) (u : Field) : Plane → Matrix2 := by
  classical
  exact if h : ∃ G, weakJac Ω u G then h.choose else 0

def formSpace (Ω : Region) (u : Field) : Prop :=
  energySpace Ω u ∧ (∃ G, weakJac Ω u G) ∧
    weakJac univ (Ω.indicator u) (Ω.indicator (grad Ω u))

def rotate (x : Plane) : Plane := !₂[-x 1, x 0]

/-- At t > 0, Oseen flow from a unit point vortex, with the removable value zero. -/
def oseen (t : ℝ) (x : Plane) : Plane :=
  ((1 - Real.exp (-‖x‖^2 / (4*t))) / (2*Real.pi*‖x‖^2)) • rotate x

def theta (t : ℝ) : Field := oseen (1+t)

def truncated (χ : Plane → ℝ) (t : ℝ) (x : Plane) : Plane := χ x • theta t x

def velocity (χ : Plane → ℝ) (α : ℝ) (v : PathField) (t : ℝ) : Field :=
  α • truncated χ t + v t

def jac (φ : Field) (x : Plane) : Matrix2 :=
  WithLp.toLp 2 (fun ij => fderiv ℝ φ x (basis ij.2) ij.1)

open scoped ContDiff in
def test (Ω : Region) (φ : Field) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    ∀ x, ∑ i, jac φ x (i,i) = 0

def dotIntegral {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Region) (u v : Plane → E) : ℝ := ∫ x in Ω, inner ℝ (u x) (v x)

def tensor (u v : Plane) : Matrix2 :=
  WithLp.toLp 2 (fun ij => u ij.1 * v ij.2)

/-- Dual weak formulation using compact solenoidal spatial tests and arbitrary time intervals.
The time integrand is required to be integrable to exclude the default integral. -/
def weakNS (Ω : Region) (u : PathField) (J : Set ℝ) : Prop :=
  (∀ t ∈ J, solenoidal Ω (u t)) ∧
  ∀ φ, test Ω φ → ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
    let rhs := fun r => dotIntegral Ω (fun x => tensor (u r x) (u r x)) (jac φ)
      - dotIntegral Ω (grad Ω (u r)) (jac φ)
    IntervalIntegrable rhs volume s t ∧
      dotIntegral Ω (u t) φ - dotIntegral Ω (u s) φ = ∫ r in s..t, rhs r

/-- A solenoidal L²-continuous perturbation with the prescribed initial data,
no slip and a full velocity weak gradient almost everywhere in time, a locally
square-integrable perturbation gradient and the full interval equation from zero. -/
structure Solution (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field) (v : PathField) : Prop where
  initial : v 0 =ᵐ[volume.restrict Ω] v₀
  finite : ∀ t ≥ 0, energySpace Ω (v t)
  continuous : ContinuousOn (fun t => inL2 Ω (v t)) (Ici 0)
  noSlip : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), formSpace Ω (v t) ∧
    ∃ G, weakJac Ω (velocity χ α v t) G
  gradient : ∀ T > 0, MemLp (fun t => inL2 Ω (grad Ω (v t))) 2 (volume.restrict (Icc 0 T))
  equation : weakNS Ω (velocity χ α v) (Ici 0)

def size {E : Type} [NormedAddCommGroup E] (Ω : Region) (p : ℝ) (f : Plane → E) : ℝ :=
  lpNorm f (ENNReal.ofReal p) (volume.restrict Ω)

/-- The weight in physical time corresponding to the exponential kernel in log time. -/
def weight (t : ℝ) : ℝ := Real.sqrt (1 + t)

/-- The remainder Δuχ − ∂ₜuχ. -/
def remainder (χ : Plane → ℝ) (t : ℝ) (x : Plane) : Plane :=
  (∑ i, fderiv ℝ (fun y => fderiv ℝ (truncated χ t) y (basis i)) x (basis i)) -
    deriv (fun r => truncated χ r x) t

/-- Bounds used from the truncated-vortex estimates of Gallay–Maekawa,
Lemmas 2.1 and 2.2. Constants may depend on the cutoff. -/
structure VortexEstimates (Ω : Region) (χ : Plane → ℝ) (A : ℝ) : Prop where
  positive : 0 < A
  local_fourth : ∀ t ≥ 0, MemLp (truncated χ t) 4 (volume.restrict Ω) ∧
    size Ω 4 (truncated χ t) ≤ A
  fourth : ∀ t > 0, MemLp (truncated χ t) 4 (volume.restrict Ω) ∧
    size Ω 4 (truncated χ t) ≤ A / t ^ ((1:ℝ)/4)
  uniform : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict Ω, ‖truncated χ t x‖ ≤ A / weight t
  gradient : ∀ t ≥ 0, MemLp (jac (truncated χ t)) 2 (volume.restrict Ω) ∧
    size Ω 2 (jac (truncated χ t))^2 ≤ A / (1+t)
  pointwise_grad : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict Ω, ‖jac (truncated χ t) x‖ ≤ A / (1+t)
  remainder_dual : ∀ t ≥ 0, ∀ φ, formSpace Ω φ →
    |dotIntegral Ω (remainder χ t) φ| ≤ A / (1+t) * size Ω 2 (grad Ω φ)
  difference : ∀ t ≥ 0, ∀ s ∈ Icc 0 t,
    MemLp (truncated χ s - truncated χ t) 2 (volume.restrict Ω) ∧
    size Ω 2 (truncated χ s - truncated χ t)^2 ≤
      A * (Real.log (1+t) - Real.log (1+s))

/-- The standard two-dimensional interpolation inequality on zero extensions. -/
def Interpolation (Ω : Region) : Prop :=
  ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ f, formSpace Ω f →
    MemLp f (ENNReal.ofReal p) (volume.restrict Ω) ∧
    size Ω p f ≤ C * (size Ω 2 f ^ (2/p) * size Ω 2 (grad Ω f) ^ (1-2/p))

abbrev FluxPath := ℝ → Plane → Matrix2

/-- An integrable upper bound for the squared spatial norm, including
membership in L² at almost every time. -/
def SquareControl (Ω : Region) (F : FluxPath) : Prop :=
  ∀ T > 0, ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (F t) 2 (volume.restrict Ω) ∧ size Ω 2 (F t)^2 ≤ g t

structure EnergyPath (Ω : Region) (w : PathField) : Prop where
  finite : ∀ t ≥ 0, energySpace Ω (w t)
  continuous : ContinuousOn (fun t => inL2 Ω (w t)) (Ici 0)
  admissible : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), formSpace Ω (w t)
  square : SquareControl Ω (fun t => grad Ω (w t))

def Driven (Ω : Region) (w : PathField) (F : FluxPath) : Prop :=
  ∀ φ, test Ω φ → ∀ s ≥ 0, ∀ t ≥ s,
    IntervalIntegrable (fun r => dotIntegral Ω (F r) (jac φ)) volume s t ∧
    dotIntegral Ω (w t) φ - dotIntegral Ω (w s) φ =
      ∫ r in s..t, dotIntegral Ω (F r) (jac φ)

def enstrophy (Ω : Region) (v : PathField) (t : ℝ) := size Ω 2 (grad Ω (v t)) ^ 2

def energy (Ω : Region) (v : PathField) (t : ℝ) := size Ω 2 (v t) ^ 2

def fieldPair (Ω : Region) (G : Plane → Matrix2) (φ : Field) :=
  dotIntegral Ω G (grad Ω φ)

/-- The linear Hilbert triple energy rule for a weak equation with flux F.
It requires an energy path, square control of the gradient and the flux, and
the tested driven equation. The interval is [0,T] with T ≥ 0. -/
def EnergyRule (Ω : Region) : Prop :=
  ∀ w F, EnergyPath Ω w → SquareControl Ω F → Driven Ω w F →
    ∀ T ≥ 0, IntervalIntegrable (enstrophy Ω w) volume 0 T ∧
    AbsolutelyContinuousOnInterval (energy Ω w) 0 T ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), deriv (energy Ω w) t / 2 =
      fieldPair Ω (F t) (w t))

def mixed (u v : Field) (x : Plane) : Matrix2 := tensor (u x) (v x)

/-- The skew symmetry of transport by a solenoidal field, with one
zero-trace factor in the form space. All three fields are in L⁴ and the
differentiated factors have L² weak Jacobians. -/
def TransportByParts (Ω : Region) : Prop :=
  ∀ d u b J, formSpace Ω d → MemLp d 4 (volume.restrict Ω) →
    solenoidal Ω u → MemLp u 4 (volume.restrict Ω) →
    MemLp b 4 (volume.restrict Ω) → weakJac Ω b J →
    dotIntegral Ω (mixed b u) (grad Ω d) = -dotIntegral Ω (mixed d u) J

def quadratic (u : Field) (x : Plane) := tensor (u x) (u x)

/-- The convective acceleration of the cutoff vortex is a pressure gradient.
The identity is required only against solenoidal zero-trace fields. -/
def StationaryBackground (Ω : Region) (χ : Plane → ℝ) : Prop :=
  ∀ t ≥ 0, solenoidal Ω (truncated χ t) ∧
    ∀ φ, formSpace Ω φ → dotIntegral Ω (quadratic (truncated χ t)) (grad Ω φ) = 0

def EnergyBudget (n y : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ t ≥ 0, ∀ s ∈ Icc 0 t, n t + (∫ r in s..t, y r) ≤
    C * (n s + 1 + Real.log (1 + t) - Real.log (1 + s))

/-- Lemma 2.2. One constant works for all 0 ≤ s ≤ t. -/
def TwoTime (Ω : Region) (v : PathField) : Prop :=
  ∃ C : ℝ, 0 < C ∧ EnergyBudget (energy Ω v) (enstrophy Ω v) C

/-- The part of positive-time regularity stated in Gallay–Maekawa,
Remark 3.3 and Section 4. -/
def FormContinuous (Ω : Region) (v : PathField) : Prop :=
  (∀ r > 0, formSpace Ω (v r)) ∧
    ContinuousOn (fun r => inL2 Ω (grad Ω (v r))) (Ioi 0)

/-- The weak equation for a general vector source and tensor flux.
Time-integrability is required for every compact test. -/
def LinearEquation (Ω : Region) (v : PathField) (F : FluxPath) (g : PathField) : Prop :=
  ∀ φ, test Ω φ → ∀ s ≥ 0, ∀ t ≥ s,
    let rhs := fun r => dotIntegral Ω (F r) (jac φ) -
      dotIntegral Ω (grad Ω (v r)) (jac φ) + dotIntegral Ω (g r) φ
    IntervalIntegrable rhs volume s t ∧
    dotIntegral Ω (v t) φ - dotIntegral Ω (v s) φ = ∫ r in s..t, rhs r

/-- Tensor in the perturbation equation. -/
def flux (χ : Plane → ℝ) (α : ℝ) (v : PathField) (t : ℝ) (x : Plane) : Matrix2 :=
  tensor (v t x) (v t x) + α •
    (tensor (truncated χ t x) (v t x) + tensor (v t x) (truncated χ t x))

def vortexForce (χ : Plane → ℝ) (α : ℝ) (t : ℝ) : Field := α • remainder χ t

def advectionTest (Ω : Region) (d u : Field) (J : Plane → Matrix2) : ℝ :=
  dotIntegral Ω (fun x => tensor (d x) (u x)) J

/-- The convective right side of Gallay–Maekawa (23) tested against a
compact solenoidal field. The diffusion term is included. -/
def testedEvolution (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v : PathField)
    (φ : Field) (r : ℝ) : ℝ :=
  -advectionTest Ω φ (v r) (grad Ω (v r)) +
    α * (-advectionTest Ω φ (truncated χ r) (grad Ω (v r)) -
      advectionTest Ω φ (v r) (jac (truncated χ r)) + dotIntegral Ω (remainder χ r) φ) -
    dotIntegral Ω (grad Ω (v r)) (grad Ω φ)

/-- The existence input from Remark 3.3 and Section 4 of Gallay–Maekawa.
Only the positive-time tested derivative and finiteness of the dissipation
integral in (38) are used in addition to the stated path properties. -/
structure ConvectiveData (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field)
    (v : PathField) : Prop where
  initial : v 0 =ᵐ[volume.restrict Ω] v₀
  finite : ∀ t ≥ 0, energySpace Ω (v t)
  continuous : ContinuousOn (fun t => inL2 Ω (v t)) (Ici 0)
  form : FormContinuous Ω v
  dissipation : ∀ T > 0, IntervalIntegrable (enstrophy Ω v) volume 0 T
  equation : ∀ φ, test Ω φ → ∀ r > 0,
    HasDerivAt (fun t => dotIntegral Ω (v t) φ) (testedEvolution Ω χ α v φ r) r

def ConvectiveExistence (Ω : Region) (χ : Plane → ℝ) (α : ℝ) : Prop :=
  ∀ v₀, energySpace Ω v₀ → ∃ v, ConvectiveData Ω χ α v₀ v

/-- Energy existence with positive-time form continuity and the quantitative
bounds of Gallay and Maekawa on the same cutoff. -/
def GallayMaekawa (Ω : Region) (χ : Plane → ℝ) (α : ℝ) : Prop :=
  ConvectiveExistence Ω χ α ∧ ∃ A : ℝ, VortexEstimates Ω χ A

/-- Dan–Shibata, Theorem 1.2, at q=2. -/
def DanShibata (Ω : Region) (S : ℝ → Field → Field) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f, energySpace Ω f → ∀ t > 0,
    MemLp (S t f) ⊤ (volume.restrict Ω) ∧
    lpNorm (S t f) ⊤ (volume.restrict Ω) ≤ C / Real.sqrt t * size Ω 2 f

/-- The graph of the Dirichlet Stokes operator as a quadratic form. -/
def stokesGraph (Ω : Region) (u a : Field) : Prop :=
  formSpace Ω u ∧ energySpace Ω a ∧ ∀ φ, formSpace Ω φ →
    dotIntegral Ω a φ = dotIntegral Ω (grad Ω u) (grad Ω φ)

/-- Characterization of the Dirichlet Stokes heat equation in the energy space.
The operator acts on spatial equivalence classes. At positive times the orbit
is differentiable with derivative minus its Stokes image. -/
structure StokesEvolution (Ω : Region) (S : ℝ → Field → Field) : Prop where
  initial : ∀ f, energySpace Ω f → S 0 f =ᵐ[volume.restrict Ω] f
  congr : ∀ f g, energySpace Ω f → f =ᵐ[volume.restrict Ω] g →
    ∀ t ≥ 0, S t f =ᵐ[volume.restrict Ω] S t g
  finite : ∀ f, energySpace Ω f → ∀ t ≥ 0, energySpace Ω (S t f)
  continuous : ∀ f, energySpace Ω f → ContinuousOn (fun t => inL2 Ω (S t f)) (Ici 0)
  generator : ∀ f, energySpace Ω f → ∀ t > 0, ∃ a, stokesGraph Ω (S t f) a ∧
    HasDerivAt (fun r => inL2 Ω (S r f)) (-(inL2 Ω a)) t

/-- Scalar spectral measure of one energy vector. The operator is nonnegative
and injective, so the nonpositive axis has measure zero.
The formulas specialize the spectral theorem to the heat multiplier and
the projection on the interval from zero to l. -/
def SpectralVector (Ω : Region) (S P : ℝ → Field → Field) (f : Field) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, 0 < x) ∧
    size Ω 2 f ^ 2 = μ.real univ ∧
    (formSpace Ω f → Integrable (fun x : ℝ => x) μ ∧
      size Ω 2 (grad Ω f) ^ 2 = ∫ x : ℝ, x ∂μ) ∧
    (∀ t > 0, formSpace Ω (S t f) ∧
      size Ω 2 (S t f) ^ 2 = (∫ x, Real.exp (-(2*t)*x) ∂μ) ∧
      size Ω 2 (grad Ω (S t f)) ^ 2 = (∫ x, x * Real.exp (-(2*t)*x) ∂μ) ∧
      size Ω 2 (S t f - f) ^ 2 = (∫ x, (1 - Real.exp (-t*x))^2 ∂μ)) ∧
    ∀ l > 0, formSpace Ω (P l f) ∧ size Ω 2 (P l f) ^ 2 = μ.real (Iic l) ∧
      size Ω 2 (f - P l f) ^ 2 = μ.real (Ioi l) ∧
      size Ω 2 (grad Ω (P l f)) ^ 2 = (∫ x in Iic l, x ∂μ) ∧
      dotIntegral Ω f (P l f) = μ.real (Iic l)

def backwardTest (Ω : Region) (S : ℝ → Field → Field) (F : FluxPath) (g : PathField)
    (t : ℝ) (φ : Field) (r : ℝ) : ℝ :=
  fieldPair Ω (F r) (S (t-r) φ) + dotIntegral Ω (g r) (S (t-r) φ)

/-- Variation of constants for a general linear equation with a matrix
flux under square control and a solenoidal vector source locally bounded
in L² from time zero. Use energy paths, 0 ≤ s < t and form-space tests. -/
def Variation (Ω : Region) (S : ℝ → Field → Field) : Prop :=
  ∀ v F g, EnergyPath Ω v → SquareControl Ω F →
    (∀ t ≥ 0, energySpace Ω (g t)) →
    (∀ T > 0, ∃ K : ℝ, ∀ t ∈ Icc 0 T, size Ω 2 (g t) ≤ K) →
    LinearEquation Ω v F g → ∀ s ≥ 0, ∀ t > s, ∀ φ, formSpace Ω φ →
      IntervalIntegrable (backwardTest Ω S F g t φ) volume s t ∧
      dotIntegral Ω (v t) φ = dotIntegral Ω (S (t-s) (v s)) φ +
        ∫ r in s..t, backwardTest Ω S F g t φ r

structure StokesCalculus (Ω : Region) (S P : ℝ → Field → Field) : Prop where
  heat : StokesEvolution Ω S
  spectral : ∀ f, energySpace Ω f → SpectralVector Ω S P f
  variation : Variation Ω S

/-- The L² remainder bound and solenoidal condition for the truncated vortex. -/
def RemainderData (Ω : Region) (χ : Plane → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 0, energySpace Ω (remainder χ t) ∧
    size Ω 2 (remainder χ t) ≤ B / (1+t)

def forcePair (Ω : Region) (F : FluxPath) (g : PathField) (r : ℝ) (φ : Field) :=
  dotIntegral Ω (F r) (jac φ) + dotIntegral Ω (g r) φ

def LocalControl (Ω : Region) (F : FluxPath) (g : PathField) (N : Field → ℝ) : Prop :=
  ∀ s > 0, ∀ t > s, ∃ K : ℝ, 0 < K ∧ ∀ r ∈ Icc s t,
    ∀ φ, test Ω φ → |forcePair Ω F g r φ| ≤ K * N φ

abbrev TimeDerivative (Ω : Region) := ℝ → Lp Plane 2 (volume.restrict Ω)

/-- Strong regularity restricted to one compact time interval. -/
structure StrongOn (Ω : Region) (v a : PathField) (w : TimeDerivative Ω)
    (s t : ℝ) : Prop where
  form : ∀ r ∈ Icc s t, formSpace Ω (v r)
  graph : ∀ᵐ r ∂volume.restrict (Ioo s t), stokesGraph Ω (v r) (a r)
  continuous : ContinuousOn (fun r => inL2 Ω (grad Ω (v r))) (Icc s t)
  operator : MemLp (fun r => inL2 Ω (a r)) 2 (volume.restrict (Icc s t))
  derivative : MemLp w 2 (volume.restrict (Icc s t))
  primitive : ∀ l ∈ Icc s t, ∀ r ∈ Icc s t,
    inL2 Ω (v r) - inL2 Ω (v l) = ∫ u in l..r, w u

/-- Two regularity properties of the linear Stokes system with general data.
A locally bounded source in the sum of L² and L⁴⁄³ gives a bounded velocity
on positive-time intervals. A locally bounded source in L² gives maximal
regularity, with the same dual norm bound for the projected source.
These are bounds on compact solenoidal tests for energy paths with form
continuity and the flux and source control specified below. -/
structure StokesInterior (Ω : Region) : Prop where
  smooth : ∀ v F g, EnergyPath Ω v → FormContinuous Ω v → SquareControl Ω F →
    (∀ r > 0, MemLp (F r) 2 (volume.restrict Ω) ∧ energySpace Ω (g r)) →
    LinearEquation Ω v F g → LocalControl Ω F g (fun φ => size Ω 4 φ + size Ω 2 φ) →
    ∀ s > 0, ∀ t > s, ∃ K : ℝ, 0 < K ∧ ∀ r ∈ Icc s t,
      MemLp (v r) ⊤ (volume.restrict Ω) ∧ lpNorm (v r) ⊤ (volume.restrict Ω) ≤ K
  maximal : ∀ v F g, EnergyPath Ω v → FormContinuous Ω v → SquareControl Ω F →
    (∀ r > 0, MemLp (F r) 2 (volume.restrict Ω) ∧ energySpace Ω (g r)) →
    LinearEquation Ω v F g → LocalControl Ω F g (size Ω 2) →
    ∃ a : PathField, ∀ s > 0, ∀ t > s, ∃ w : TimeDerivative Ω,
      StrongOn Ω v a w s t ∧ ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ M : ℝ, 0 ≤ M →
      (∀ φ, test Ω φ → |forcePair Ω F g r φ| ≤ M * size Ω 2 φ) →
      ∀ d, energySpace Ω d →
      |inner ℝ (w r) (inL2 Ω d) + dotIntegral Ω (a r) d| ≤ M * size Ω 2 d

def SameFlow (Ω : Region) (J : Set ℝ) (v w : PathField) : Prop :=
  ∀ t ∈ J, v t =ᵐ[volume.restrict Ω] w t

def StrongRegularity (Ω : Region) (v a : PathField) : Prop :=
  (∀ t > 0, formSpace Ω (v t)) ∧
  (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), stokesGraph Ω (v t) (a t)) ∧
  ∀ δ > 0, ∀ T > δ,
    ContinuousOn (fun t => inL2 Ω (grad Ω (v t))) (Icc δ T) ∧
    MemLp (fun t => inL2 Ω (a t)) 2 (volume.restrict (Icc δ T)) ∧
    ∃ w : ℝ → Lp Plane 2 (volume.restrict Ω),
      MemLp w 2 (volume.restrict (Icc δ T)) ∧
      ∀ s ∈ Icc δ T, ∀ r ∈ Icc δ T,
        inL2 Ω (v r) - inL2 Ω (v s) = ∫ t in s..r, w t

def GradientInequality (n y z : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), deriv y r + z r ≤
    C * (n r * y r + 1 / (1 + r)) * y r + C * (1 + n r) / (1 + r)^2

/-- The graph value a is Av. Its squared norm is used only almost everywhere in time. -/
def stokesSize (Ω : Region) (a : PathField) (t : ℝ) : ℝ := size Ω 2 (a t) ^ 2

/-- Proposition 2.1. Uniqueness is spatial equality almost everywhere at each
nonnegative time among energy solutions. The form condition holds at every
positive time. The graph identity and differential bound hold almost everywhere
in positive time, with enstrophy absolutely continuous on compact positive intervals. -/
def WellPosed (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field) : Prop :=
  ∃ v a : PathField, Solution Ω χ α v₀ v ∧
    (∀ w, Solution Ω χ α v₀ w → SameFlow Ω (Ici 0) w v) ∧
    StrongRegularity Ω v a ∧
    (∀ s > 0, ∀ t ≥ s, AbsolutelyContinuousOnInterval (enstrophy Ω v) s t) ∧
    ∃ C : ℝ, 0 < C ∧ GradientInequality (energy Ω v) (enstrophy Ω v) (stokesSize Ω a) C

def SmoothBound (y z : ℝ → ℝ) (t K : ℝ) : Prop :=
  t * y t + t * (∫ s in 3*t/4..t, z s) ≤ K

def Smoothing (n y z : ℝ → ℝ) : Prop :=
  ∀ N : ℝ, 0 < N → ∃ K : ℝ, 0 < K ∧
    ∀ t ≥ 1, (∀ s ∈ Icc (t/2) t, n s ≤ N) → SmoothBound y z t K

/-- Lemma 2.3. For N > 0 and t ≥ 1 the squared L² norm of the perturbation
is bounded by N throughout [t/2,t] in the premise. -/
def Smoothed (Ω : Region) (v a : PathField) : Prop :=
  Smoothing (energy Ω v) (enstrophy Ω v) (stokesSize Ω a)

/-- Proposition 3.1. The L² norm of the perturbation is bounded from time zero,
and its squared gradient norm times t is bounded from time one. -/
def Bounded (Ω : Region) (v : PathField) : Prop :=
  ∃ K : ℝ, 0 < K ∧ (∀ t ≥ 0, size Ω 2 (v t) ≤ K) ∧
    (∀ t ≥ 1, t * enstrophy Ω v t ≤ K)

/-- Lemma 3.2 for t ≥ 1 with the Stokes semigroup S, tested on solenoidal
L² fields with square-integrable weak gradient and zero trace. -/
def LowFrequency (Ω : Region) (v₀ : Field) (v : PathField) (S : ℝ → Field → Field) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 1, ∀ φ, formSpace Ω φ →
    |dotIntegral Ω (v t) φ| ≤ size Ω 2 (S t v₀) * size Ω 2 φ +
      C * Real.sqrt t * size Ω 2 (grad Ω φ)

/-- Sobolev integration by parts for three L⁴ fields on the plane, with
solenoidal transport and L² weak Jacobians of the differentiated factors.
The two differentiated factors may have infinite second norm at infinity. -/
def PlaneByParts : Prop :=
  ∀ u d b : Field, ∀ D B, solenoidal univ u → MemLp u 4 volume →
    MemLp d 4 volume → MemLp b 4 volume → weakJac univ d D → weakJac univ b B →
    dotIntegral univ (fun x => tensor (b x) (u x)) D =
      -dotIntegral univ (fun x => tensor (d x) (u x)) B

def gaussian (t : ℝ) (x : Plane) : ℝ :=
  Real.exp (-‖x‖^2 / (4*t)) / (4 * Real.pi * t)

def heatAction (h : ℝ) (ω : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, gaussian h (x-y) * ω y

def curl (v : Field) (x : Plane) : ℝ :=
  grad univ v x (1,0) - grad univ v x (0,1)

def recip (p : ℝ≥0∞) : ℝ := (p⁻¹).toReal

def inLpReal (p : ℝ≥0∞) (ω : Plane → ℝ) : Lp ℝ p (volume : Measure Plane) := by
  classical
  exact if h : MemLp ω p volume then h.toLp ω else 0

def kernelPower (p q : ℝ≥0∞) : ℝ := -(1:ℝ)/2 - recip p + recip q

def convolveFlux (h : ℝ) (F : Field) (x : Plane) : ℝ :=
  ∫ y, inner ℝ ((-gaussian h (x-y) / (2*h)) • (x-y)) (F y)

def integratedFlux (s t : ℝ) (F : PathField) (x : Plane) :=
  ∫ r in s..t, convolveFlux (t-r) (F r) x

abbrev Vorticity := ℝ → Plane → ℝ

def perpTest (φ : Plane → ℝ) (x : Plane) : Plane := !₂[-partialAt 1 φ x, partialAt 0 φ x]

def DistributionalCurl (u : Field) (ω : Plane → ℝ) : Prop :=
  ∀ φ, scalarTest univ φ →
    (∫ x, ω x * φ x) = -dotIntegral univ u (perpTest φ)

def scalarGradient (φ : Plane → ℝ) (x : Plane) : Plane :=
  !₂[partialAt 0 φ x, partialAt 1 φ x]

def scalarPair (w φ : Plane → ℝ) := ∫ x, w x * φ x

/-- An arbitrary linear heat equation with flux F. The Laplacian term is
written using a vector potential u for the scalar W. In distributions,
pairing the two Jacobians is the pairing of W with the scalar Laplacian. -/
def ScalarHeat (W : Vorticity) (F : PathField) : Prop :=
  ∃ u : PathField, (∀ t > 0, DistributionalCurl (u t) (W t) ∧
    MemLp (u t) 4 volume ∧ ∃ G, weakJac univ (u t) G) ∧
  ∀ φ, scalarTest univ φ → ∀ s > 0, ∀ t > s,
    let rhs := fun r => dotIntegral univ (F r) (scalarGradient φ) +
      dotIntegral univ (grad univ (u r)) (jac (perpTest φ))
    IntervalIntegrable rhs volume s t ∧
      scalarPair (W t) φ - scalarPair (W s) φ = ∫ r in s..t, rhs r

section
variable {E : Type} [NormedAddCommGroup E]
/-- A power bound that includes membership at every positive time. -/
def LpPower (p : ℝ≥0∞) (a : ℝ) (f : ℝ → Plane → E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t > 0, MemLp (f t) p volume ∧ lpNorm (f t) p volume ≤ C * t^a
end

def heatKernelFormula (W : Vorticity) (F : PathField) : Prop :=
  ∀ s > 0, ∀ t > s, ∀ᵐ x ∂volume,
    Integrable (fun y => gaussian (t-s) (x-y) * W s y) volume ∧
    IntervalIntegrable (fun r => convolveFlux (t-r) (F r) x) volume s t ∧
    W t x = heatAction (t-s) (W s) x - ∫ r in s..t, convolveFlux (t-r) (F r) x

/-- Generic linear heat-kernel facts. The flux estimate is a Young and
Minkowski bound for 1 ≤ p ≤ q ≤ ∞ and 0 < s < t. The kernel power must
exceed −1, the weighted norm majorant must be integrable and the convolution
must be time integrable almost everywhere in space. No initial point vortex,
zero-time Duhamel formula or continuity of a forced solution is presumed. -/
structure GaussianOperators : Prop where
  semigroup : ∀ h > 0, ∀ s > 0, ∀ x,
    Integrable (fun y => gaussian h (x-y) * gaussian s y) volume ∧
    heatAction h (gaussian s) x = gaussian (s+h) x
  rotated : ∀ x, ∃ p : PathField, (∀ h > 0, energySpace univ (p h)) ∧
    (∀ t > 0, Tendsto (fun h => size univ 2 (p h - p t)) (𝓝 t) (𝓝 0)) ∧
    ∀ h > 0, ∀ f, energySpace univ f → (∃ G, weakJac univ f G) →
      Integrable (fun y => gaussian h (x-y) * curl f y) volume ∧
      heatAction h (curl f) x = dotIntegral univ f (p h)
  heat : ∀ p q, 1 ≤ p → p ≤ q → ∃ K : ℝ, 0 < K ∧
    ∀ h > 0, ∀ f, MemLp f p volume → MemLp (heatAction h f) q volume ∧
      lpNorm (heatAction h f) q volume ≤ K * h^(recip q-recip p) * lpNorm f p volume
  continuous : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], ∀ f, MemLp f q volume →
    ContinuousOn (fun h => inLpReal q (heatAction h f)) (Ioi 0)
  flux : ∀ p q, 1 ≤ p → p ≤ q → -1 < kernelPower p q →
    ∃ K : ℝ, 0 < K ∧ ∀ (s t : ℝ), 0 < s → s < t → ∀ (F : PathField) (m : ℝ → ℝ),
    (∀ r ∈ Ioo s t, MemLp (F r) p volume ∧ lpNorm (F r) p volume ≤ m r) →
    IntervalIntegrable (fun r => (t-r)^(kernelPower p q) * m r) volume s t →
    (∀ᵐ x ∂volume, IntervalIntegrable (fun r => convolveFlux (t-r) (F r) x) volume s t) →
    MemLp (integratedFlux s t F) q volume ∧
    lpNorm (integratedFlux s t F) q volume ≤
      K * ∫ r in s..t, (t-r)^(kernelPower p q) * m r
  formula : ∀ W F p b, ScalarHeat W F → LpPower 2 (-(1:ℝ)/2) W →
    1 ≤ p → LpPower p b F → heatKernelFormula W F

/-- The solenoidal density fact used in the paper is for rotated gradients
of smooth compactly supported scalar functions. -/
def DenseStreams : Prop :=
  ∀ u, energySpace univ u → ∀ ε : ℝ, 0 < ε →
    ∃ φ, scalarTest univ φ ∧ test univ (perpTest φ) ∧ size univ 2 (u - perpTest φ) < ε

def biotKernel (x : Plane) : Plane := (1 / (2 * Real.pi * ‖x‖^2)) • rotate x

def biot (ω : Plane → ℝ) (x : Plane) : Plane :=
  ∫ y, ω y • biotKernel (x-y)

def MeanDifference (f g : Field) : Prop :=
  ∀ᵐ x ∂volume, ∀ n : ℕ, 0 < n →
    ((n:ℝ)^2 * Real.pi) • (f x - g x) = ∫ z in ball x (n:ℝ), f z - g z

/-- The plane fundamental solution and the mean value property for the
difference of locally integrable divergence-free fields with equal curl.
The mean is taken at almost every center and positive integer radii. -/
structure HodgeTheory : Prop where
  kernel : ∀ ω, Integrable ω volume → MemLp ω ⊤ volume →
    solenoidal univ (biot ω) ∧ DistributionalCurl (biot ω) ω
  mean : ∀ f g : Field,
    (∀ x R, 0 < R → IntegrableOn f (ball x R) volume ∧ IntegrableOn g (ball x R) volume) →
    solenoidal univ f → solenoidal univ g →
    (∀ φ, scalarTest univ φ → dotIntegral univ f (perpTest φ) = dotIntegral univ g (perpTest φ)) →
    MeanDifference f g

def heatFlux (h : ℝ) (ω : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, inner ℝ ((-gaussian h (x-y) / (2*h)) • (x-y)) (ω y • biot ω y)

/-- The mild vorticity equation with velocity recovered by Biot–Savart.
No data at time zero are included here. -/
structure MildVorticity (W : Vorticity) : Prop where
  finite : ∀ t > 0, MemLp (W t) 1 volume ∧ MemLp (W t) ⊤ volume
  cont_one : ContinuousOn (fun t => inLpReal 1 (W t)) (Ioi 0)
  cont_top : ContinuousOn (fun t => inLpReal ⊤ (W t)) (Ioi 0)
  kernel : ∀ t > 0, ∀ᵐ x ∂volume, Integrable (fun y => W t y • biotKernel (x-y)) volume
  heat : ∀ s > 0, ∀ t > s, ∀ᵐ x ∂volume,
    Integrable (fun y => gaussian (t-s) (x-y) * W s y) volume ∧
    IntervalIntegrable (fun r => heatFlux (t-r) (W r) x) volume s t ∧
    W t x = heatAction (t-s) (W s) x - ∫ r in s..t, heatFlux (t-r) (W r) x

def UniformL1 (W : Vorticity) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t > 0, (∫ x, |W t x|) ≤ K

def PointTrace (β : ℝ) (W : Vorticity) : Prop :=
  ∀ φ : Plane → ℝ, Continuous φ → Tendsto φ (cocompact Plane) (𝓝 0) →
    Tendsto (fun t => ∫ x, W t x * φ x) (𝓝[>] 0) (𝓝 (β * φ 0))

/-- Gallagher, Gallay and Lions, Theorem 1.1, applied on every positive time interval. -/
def GallagherGallayLions : Prop :=
  ∀ (β : ℝ) (W : Vorticity), MildVorticity W → UniformL1 W → PointTrace β W →
    ∀ t > 0, W t =ᵐ[volume] (fun x => β * gaussian t x)

def planeVelocity (β : ℝ) (V : PathField) (t : ℝ) : Field := β • oseen t + V t

structure PlaneSolution (β : ℝ) (V : PathField) : Prop where
  finite : ∀ t > 0, energySpace univ (V t)
  gradient : ∀ t > 0, ∃ G, weakJac univ (V t) G
  continuous : ContinuousOn (fun t => inL2 univ (V t)) (Ioi 0)
  bounded : ∃ K : ℝ, 0 < K ∧ ∀ t > 0, size univ 2 (V t) +
    Real.sqrt t * size univ 2 (grad univ (V t)) ≤ K
  equation : weakNS univ (planeVelocity β V) (Ioi 0)

def WeakTrace (V : PathField) : Prop :=
  ∀ φ : Field, energySpace univ φ →
    Tendsto (fun t => dotIntegral univ (V t) φ) (𝓝[>] 0) (𝓝 0)

/-- Proposition 4.1. For L²-continuous solenoidal perturbations on positive times
with uniformly bounded L² norm and scaled gradient norm, the full interval
equation and weak solenoidal trace zero, the perturbation vanishes almost
everywhere in space at every positive time. -/
def PlaneUniqueness : Prop :=
  ∀ β V, PlaneSolution β V → WeakTrace V → SameFlow univ (Ioi 0) V 0

def overBall (f : Plane → ℝ) (R : ℝ) (x : Plane) : ℝ := ∫ z in ball x R, f z

/-- The two-dimensional Gagliardo–Nirenberg inequality on balls, in
scale-invariant form. Assume a whole-plane L² and L⁴ field with an L² weak Jacobian. -/
def BallInterpolation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Field) (G : Plane → Matrix2), MemLp f 2 volume →
    MemLp f 4 volume → weakJac univ f G →
    ∀ x R, 0 < R →
      overBall (fun y => ‖f y‖^4) R x ≤
        C * overBall (fun y => ‖f y‖^2) R x *
          (overBall (fun y => ‖G y‖^2) R x + overBall (fun y => ‖f y‖^2) R x / R^2)

abbrev LocalProduct := ∀ R : ℝ, Lp Plane 2 (volume.restrict (ball (0 : Plane) R))

def restrictField (R : ℝ) (u : Field) := inL2 (ball 0 R) u

def samples (u : Field) : LocalProduct := fun R => restrictField R u

def SpatialBounds (u : Field) (N D : ℝ) : Prop :=
  energySpace univ u ∧ (∃ G, weakJac univ u G) ∧
  size univ 2 u ≤ N ∧ size univ 2 (grad univ u) ≤ D

/-- A spatial compact embedding statement for solenoidal fields with common
positive bounds on the global L² norms of field and weak gradient. Its conclusion concerns only fields on the plane, with no time
variable or evolution. -/
def SpatialRellich : Prop :=
  ∀ N D : ℝ, 0 < N → 0 < D → IsCompact (samples '' {u | SpatialBounds u N D})

def err (α : ℝ) (u : PathField) (t : ℝ) := u t - α • theta t

/-- The limits in Theorem 1.1, with membership from time one and each finite real exponent p ≥ 2. -/
def Converges (Ω : Region) (α : ℝ) (u : PathField) : Prop :=
  (∀ t ≥ 1, (∃ G, weakJac Ω (err α u t) G) ∧
    ∀ p : ℝ, 2 ≤ p → MemLp (err α u t) (ENNReal.ofReal p) (volume.restrict Ω)) ∧
  Tendsto (fun t => size Ω 2 (err α u t) +
    Real.sqrt t * size Ω 2 (grad Ω (err α u t))) atTop (𝓝 0) ∧
  ∀ p : ℝ, 2 ≤ p → Tendsto (fun t => t ^ ((1 : ℝ) / 2 - 1 / p) *
    size Ω p (err α u t)) atTop (𝓝 0)

/-- Theorem 1.1, including existence of the solution and convergence of any solution. -/
def MainClaim (Ω : Region) (χ : Plane → ℝ) (α : ℝ) (v₀ : Field) : Prop :=
  (∃ v, Solution Ω χ α v₀ v) ∧
  ∀ v, Solution Ω χ α v₀ v → Converges Ω α (velocity χ α v)

/-- Proposition 5.1. The perturbation belongs to L⁴ from time one and
its L⁴ norm times the fourth root of time tends to zero. -/
def FourthDecay (Ω : Region) (v : PathField) : Prop :=
  (∀ t ≥ 1, MemLp (v t) 4 (volume.restrict Ω)) ∧
  Tendsto (fun t => t ^ ((1:ℝ)/4) * size Ω 4 (v t)) atTop (𝓝 0)

variable {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field} {S P : ℝ → Field → Field}

/-- Lemma 2.2 for an energy solution on a smooth exterior domain with the
stated cutoff. Assume the vortex estimates, interpolation, the linear energy
rule, transport integration by parts, solenoidality of the cutoff vortex and
cancellation of its convective term. -/
theorem two_time_energy {v : PathField}
    (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hv : Solution Ω χ α v₀ v)
    {A : ℝ} (ha : VortexEstimates Ω χ A) (hi : Interpolation Ω)
    (her : EnergyRule Ω) (hbp : TransportByParts Ω) (hstat : StationaryBackground Ω χ) :
    TwoTime Ω v := by sorry

/-- Propositions 2.1 and 3.1 and Lemmas 2.3 and 3.2. For the exterior domain,
cutoff and finite-energy solenoidal data, assume Gallay–Maekawa existence
with positive-time form continuity, finite dissipation on compact time
intervals and the vortex bounds, Dan–Shibata smoothing, Stokes calculus
including variation of constants, interior linear regularity,
interpolation, energy testing, transport integration by parts,
the solenoidal background with pressure cancellation and the remainder bounds.
The same Stokes image gives regularity and smoothing for each solution. -/
theorem positive_and_energy (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (hgm : GallayMaekawa Ω χ α) (hds : DanShibata Ω S)
    (hc₀ : StokesCalculus Ω S P) (hi : Interpolation Ω)
    (her : EnergyRule Ω) (hbp : TransportByParts Ω) (hstat : StationaryBackground Ω χ)
    (hR : RemainderData Ω χ) (hloc : StokesInterior Ω) :
    WellPosed Ω χ α v₀ ∧ ∀ v, Solution Ω χ α v₀ v →
      ∃ a, StrongRegularity Ω v a ∧ Smoothed Ω v a ∧ Bounded Ω v ∧ LowFrequency Ω v₀ v S := by sorry

/-- Proposition 4.1 for the plane solution class with weak solenoidal trace
zero. Assume interpolation, transport integration by parts, the Gaussian
operator and linear heat identities and estimates, density of rotated tests,
the Biot–Savart and mean value identities and point-vortex uniqueness. -/
theorem whole_plane (hi : Interpolation univ) (hibp : PlaneByParts) (hh : GaussianOperators)
    (hd : DenseStreams) (hhodge : HodgeTheory) (hggl : GallagherGallayLions) :
    PlaneUniqueness := by sorry

/-- Theorem 1.1 and Proposition 5.1 for arbitrary circulation and solenoidal
finite-energy data in a smooth exterior domain. Assume the cutoff conditions,
Gallay–Maekawa existence with form continuity, finite dissipation on compact
time intervals and vortex bounds, Dan–Shibata smoothing, Stokes evolution,
spectral identities, variation of constants, linear interior regularity,
the linear energy rule, solenoidal background and remainder properties,
pressure cancellation, interpolation and integration by parts on the domain
and the plane, Gaussian bounds and heat formulas, divergence and curl
identities, the mean value property, density of rotated tests, point-vortex
uniqueness, interpolation on balls and spatial compactness. -/
theorem convergence_and_decay (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (hgm : GallayMaekawa Ω χ α) (hds : DanShibata Ω S) (hggl : GallagherGallayLions)
    (hc₀ : StokesCalculus Ω S P) (hi : Interpolation Ω)
    (her : EnergyRule Ω) (hbp : TransportByParts Ω) (hstat : StationaryBackground Ω χ)
    (hh : HodgeTheory) (hR : RemainderData Ω χ)
    (hloc : StokesInterior Ω) (hd : DenseStreams)
    (hball : BallInterpolation) (hsp : SpatialRellich)
    (hi₀ : Interpolation univ) (hp : PlaneByParts) (hlin : GaussianOperators) :
    MainClaim Ω χ α v₀ ∧ ∀ v, Solution Ω χ α v₀ v → FourthDecay Ω v := by sorry

end ExteriorFlow
