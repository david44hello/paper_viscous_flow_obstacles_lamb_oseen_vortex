<!-- LIVE-LINKS-START -->
**Checked by Lean 4 and nanoda. Statements compared with Comparator.**

The four compared theorems prove the eight numbered conclusions given cited results, additional analytic hypotheses, and steps of this paper's own proof of Proposition 2.1 (existence, finite dissipation, and positive-time form continuity, also cited from Gallay–Maekawa). The library declares no custom Lean axioms.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel checked the proofs with their stated hypotheses. | passed |
| nanoda | An independent checker accepted the four exported proofs and their dependencies. | passed |
| Comparator | The four proved theorems match their stated Lean declarations in `RegistryChallenge.lean`. | passed |

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_viscous_flow_obstacles_lamb_oseen_vortex/
<!-- LIVE-LINKS-END -->

# Exterior flow and convergence to the Lamb–Oseen vortex

Dave Goel · 2026

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_viscous_flow_obstacles_lamb_oseen_vortex).

**Conditional formalization.** Four conditional theorems in Lean 4.37.1 give deductions of the eight numbered results of [version 1](https://doi.org/10.5281/zenodo.25769930). The circulation may be any real number. The external results and general analytic inputs listed below are explicit theorem hypotheses. These inputs are not proved in this repository.

**Domain and data.** The exterior domain is open and connected, with smooth boundary and nonempty compact complement. The smooth radial cutoff takes values in [0,1]. It vanishes through radius R and equals one from 2R, with R ≥ 1 and the complement inside the open R-ball. The initial perturbation is in L² and its zero extension is divergence-free.

**What is assumed in Proposition 2.1.** For every such initial perturbation the Gallay–Maekawa input includes existence for the perturbation equation, continuity in the form norm at positive times and finite dissipation on bounded time intervals. The paper also gives its own construction. Lean takes these parts as hypotheses. It converts the tested convective equation at positive times to the interval equation including time zero. It proves uniqueness, the additional regularity, the quadratic form chain rule and the differential inequality using the inputs below.

**Other analytic inputs.** These include the truncated-vortex bounds, solenoidality of the cutoff vortex, cancellation of its convective term against solenoidal zero-trace fields, and bounds and solenoidality of the remainder. The two-time inequality uses the vortex estimates, solenoidality and pressure cancellation of the background, the linear energy identity, interpolation and integration by parts. The other exterior results also use the Gallay–Maekawa existence hypothesis described above, the remainder properties, the Dan–Shibata estimate, Stokes evolution, spectral identities, variation of constants and linear interior regularity. The plane argument assumes interpolation, integration by parts, Gaussian bounds, the Gaussian composition law, the formula for heat evolution of a curl as an L² pairing with a continuous family of solenoidal fields, continuity of free heat orbits, the positive-time heat representation for suitable fluxes, the divergence and curl of the Biot–Savart field, a mean value identity for the difference of two locally integrable divergence-free fields with equal curl, density of rotated test gradients and the Gallagher–Gallay–Lions point-vortex theorem. The final argument also assumes spatial compactness and interpolation on balls.

The [proof guide](WHAT_TO_READ.md) describes the sources and the precise forms used. In particular, the velocity equation uses smooth compactly supported solenoidal spatial tests over time intervals. Lean does not verify equivalence with the equation in the dual of the form space in Proposition 2.1 or with the general spacetime distribution formulation in Proposition 4.1. Applying the outside theorems to these definitions remains an analytic step outside Lean. The [claim map](CLAIM_MAP.tsv) identifies each result and its assumptions. The combined theorem is `ExteriorFlow.conditional_results` in [Reduction.lean](ExteriorFlow/Reduction.lean).

| Printed results | Lean theorem |
| --- | --- |
| Lemma 2.2 | `two_time_energy` |
| Propositions 2.1 and 3.1, Lemmas 2.3 and 3.2 | `positive_and_energy` |
| Proposition 4.1 | `whole_plane` |
| Theorem 1.1 and Proposition 5.1 | `convergence_and_decay` |

## How to verify

Install Lean's toolchain manager, Bash and Python 3. The toolchain and manifest pin Lean and Mathlib 4.37.1. In this directory run

```sh
lake exe cache get
./scripts/check.sh
```

The script verifies the frozen statement files, builds the library and reports the kernel axioms for each exported theorem. The final line should be `Checked 409 public theorems`. No custom axioms are declared in the proof library. A kernel axiom report does not list the hypotheses of a theorem.

The four open proof bodies in [RegistryChallenge.lean](RegistryChallenge.lean) are the independent comparison targets. [RegistrySolution.lean](RegistrySolution.lean) imports the proofs. For the standard comparison use a clean Linux checkout with the pinned dependencies, Bubblewrap and the Lean toolchain binaries on the search path.

```sh
lake --no-cache comparator --config=comparator.json
```

A successful comparison ends with `Your solution is okay!`

## Two examples from the library

- The scalar uniform-energy theorem `uniform_energy_of_split` assumes the two-time energy and frequency inequalities with strictly positive constants, nonnegative profiles, continuity of the energy and local integrability of dissipation on nonnegative times. It needs no weak solution or spatial compactness.
- [Witness.lean](ExteriorFlow/Witness.lean) proves `exterior_data_nonempty`. It gives a disk exterior with a smooth cutoff, the zero solution for circulation zero and, separately, an initial velocity nonzero at some point for every nonzero circulation. This example constructs no nonzero solution and does not verify the analytic hypotheses.

See [LICENSE](../LICENSE) for terms.
