# Rearrangement and Coupling Obstructions to Strong Weak Compact Generation in Lebesgue–Bochner Spaces

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; mathematics unchanged, Palomar registry and Lean 4 formalization links added)  
**Preprint (Hexagon Math):** [hexagonmath.org/2612.00660](https://hexagonmath.org/2612.00660)  
**Preprint (Zenodo Concept DOI — latest version):** [10.5281/zenodo.24918231](https://doi.org/10.5281/zenodo.24918231) (v1: [10.5281/zenodo.24918232](https://doi.org/10.5281/zenodo.24918232))  
**Palomar Registry:** [`PALOMAR-2026-12-14-000022`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000022&version=1)  
**Lean 4 Formalization:** [`v2.01`](https://github.com/david44hello/paper_swcg_lebesgue_bochner_obstructions/tree/v2.01)

[v2 Preprint PDF](paper/Goel_SWCG_Lebesgue_Bochner_obstructions_v2.pdf) · [v2 LaTeX source](paper/Goel_SWCG_Lebesgue_Bochner_obstructions_v2.tex)

## Abstract

A classical stability problem of Schlüchtermann and Wheeler (1988), recorded as Problem 5.2 in Rodríguez's open problems list (2016), asks whether the Lebesgue–Bochner space L¹(μ, X) of Bochner-integrable X-valued functions inherits the strongly weakly compactly generated (SWCG) property from a Banach space X. For Talagrand's dyadic-tree dual E_2* over ℝ and probability measures μ, this problem was recently settled negatively via a diagonal-escape construction by Ma Yicen (November 2026), ruling out embeddability into any strongly conditionally weakly compactly generated (SCWCG) space and establishing a purely-atomic dichotomy. Working independently, we introduce a Baire-category rearrangement method in the complete metric group of measure-preserving automorphisms of the measure algebra. For an arbitrary Banach space X over ℝ or ℂ, we prove general rearrangement and coupling-stability obstructions forced by embeddability of L¹([0,1], X) into any SCWCG or SWCG space, establishing an exact purely-atomic dichotomy for every σ-finite positive measure μ across the entire finite-exponent family of p-Talagrand dyadic-tree duals E_p* (1 ≤ p < ∞) over both ℝ and ℂ. Parts of the results are verified in Lean.

## Contents

- `paper/Goel_SWCG_Lebesgue_Bochner_obstructions_v2.pdf` — Version `v2` preprint PDF (20 pages, US Letter).
- `paper/Goel_SWCG_Lebesgue_Bochner_obstructions_v2.tex` — Complete standalone comment-free LaTeX source for version `v2`.
- Lean 4 formalization preserved verbatim at tag [`v2.01`](https://github.com/david44hello/paper_swcg_lebesgue_bochner_obstructions/tree/v2.01) (registered at [`PALOMAR-2026-12-14-000022`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000022&version=1)).

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.01` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (36 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:48:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
