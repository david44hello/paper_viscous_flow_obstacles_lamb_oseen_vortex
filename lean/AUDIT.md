# Kernel axiom audit

Version 1.4 · Dave Goel · 2026-12-29

Lean checked 409 public theorems and lemmas. Four of these group the eight numbered claims of version 1. Each of the four has explicit analytic hypotheses. The [claim map](CLAIM_MAP.tsv) and [proof guide](WHAT_TO_READ.md) identify the unproved inputs, which do not appear in the list of kernel axioms.

| Paper result | Lean theorem | Kernel axioms |
| --- | --- | --- |
| Theorem 1.1 | `ExteriorFlow.convergence_and_decay` | `propext`, `Classical.choice`, `Quot.sound` |
| Proposition 2.1 | `ExteriorFlow.positive_and_energy` | `propext`, `Classical.choice`, `Quot.sound` |
| Lemma 2.2 | `ExteriorFlow.two_time_energy` | `propext`, `Classical.choice`, `Quot.sound` |
| Lemma 2.3 | `ExteriorFlow.positive_and_energy` | `propext`, `Classical.choice`, `Quot.sound` |
| Proposition 3.1 | `ExteriorFlow.positive_and_energy` | `propext`, `Classical.choice`, `Quot.sound` |
| Lemma 3.2 | `ExteriorFlow.positive_and_energy` | `propext`, `Classical.choice`, `Quot.sound` |
| Proposition 4.1 | `ExteriorFlow.whole_plane` | `propext`, `Classical.choice`, `Quot.sound` |
| Proposition 5.1 | `ExteriorFlow.convergence_and_decay` | `propext`, `Classical.choice`, `Quot.sound` |

Run `./scripts/check.sh` in this directory to check the frozen statements, build the solution, and compare the axiom report with the complete public inventory. The four open comparison targets in `RegistryChallenge.lean` are outside the solution library.
