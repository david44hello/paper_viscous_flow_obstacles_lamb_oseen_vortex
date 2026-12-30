# Planar Viscous Flow Forgets Its Obstacles and Converges to the Lamb–Oseen Vortex, However Strong the Circulation

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/WSTFN.RXFWG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25769930  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25769929

## Abstract

We prove that planar viscous flow around obstacles converges to the self-similar Lamb–Oseen vortex, for every circulation at infinity and for every initial perturbation of finite energy, however large. The flow solves the incompressible Navier–Stokes equations in a smooth two-dimensional exterior domain with the no-slip condition. The initial velocity is the sum of a vortex of circulation $\alpha$ at infinity and an arbitrary field of finite energy, that is, a square integrable divergence free field tangent to the boundary. For every real $\alpha$ the solution converges in the energy norm, the $L^2$ norm of the velocity, to the Lamb–Oseen vortex of circulation $\alpha$, and the scaled gradient converges as well. We obtain no rate. Earlier results for exterior domains assume that the circulation lies below a threshold. Iftimie, Karch and Lacave proved scaled $L^p$ convergence for $2<p<\infty$ around one obstacle, and Gallay and Maekawa proved convergence in the energy norm and of the scaled gradient, with rates, for perturbations that also lie in $L^q$ for some $1<q<2$. Our proof shows that the energy of the perturbation stays bounded, and that every rescaled limit of the flow is a flow in the whole plane issued from a point vortex or from rest. Known uniqueness theorems then identify the limit.

## Contents

- `paper/viscous_flow_obstacles_lamb_oseen_vortex_v1.pdf`: the paper (v1, 8 pages).
- `paper/viscous_flow_obstacles_lamb_oseen_vortex_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 21:50:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
