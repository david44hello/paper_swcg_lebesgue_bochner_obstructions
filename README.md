# Rearrangement and Coupling Obstructions to Strong Weak Compact Generation in Lebesgue–Bochner Spaces

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/MIKLI.GLSNU  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550602  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24918231  
**Preprint (Hexagon):** https://hexagonmath.org/2612.00660

## Abstract

A classical stability problem of Schlüchtermann and Wheeler (1988), recorded as Problem 5.2 in Rodríguez's open problems list (2016), asks whether the Lebesgue–Bochner space L¹(μ, X) of Bochner-integrable X-valued functions inherits the strongly weakly compactly generated (SWCG) property from a Banach space X. For Talagrand's dyadic-tree dual E_2* over ℝ and probability measures μ, this problem was recently settled negatively via a diagonal-escape construction by Ma Yicen (November 2026), ruling out embeddability into any strongly conditionally weakly compactly generated (SCWCG) space and establishing a purely-atomic dichotomy. Working independently, we introduce a Baire-category rearrangement method in the complete metric group of measure-preserving automorphisms of the measure algebra. For an arbitrary Banach space X over ℝ or ℂ, we prove general rearrangement and coupling-stability obstructions forced by embeddability of L¹([0,1], X) into any SCWCG or SWCG space, establishing an exact purely-atomic dichotomy for every σ-finite positive measure μ across the entire finite-exponent family of p-Talagrand dyadic-tree duals E_p* (1 ≤ p < ∞) over both ℝ and ℂ.

## Contents

- `paper/Goel_SWCG_Lebesgue_Bochner_obstructions_v3.pdf` — preprint PDF (`v3`, 20 pages)
- `paper/Goel_SWCG_Lebesgue_Bochner_obstructions_v3.tex` — LaTeX source (`v3`, compiles with `pdflatex`)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_swcg_lebesgue_bochner_obstructions/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000022&version=1 ). The one checked statement (the direction of Theorem 1.2 in which assertion 1, 2, or 3 implies assertion 4, for real and for complex scalars) is proved unconditionally using only Lean's three standard axioms. The other direction of Theorem 1.2, Theorems 1.1, 1.3, 1.4, and 1.5, Lemmas 2.1, 3.1, 3.2, 3.3, and 8.1, Propositions 8.2, A.1, A.2, and A.4, and Corollary A.3 are not formalized as stated.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.01` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (36 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:48:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:23:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
