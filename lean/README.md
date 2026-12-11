# Lebesgue–Bochner Obstructions to SWCG — Lean 4 Formalization

This Lean 4.35.0 library formalizes **42 unconditional theorems** (zero external hypotheses, zero custom axioms, zero `sorry` in proof modules) from the 20-page `v1.00` paper *Rearrangement and Coupling Obstructions to Strong Weak Compact Generation in Lebesgue–Bochner Spaces*. [Paper archive](https://doi.org/10.5281/zenodo.24918232)

| Printed result | Standalone Comparator targets (`lean/RegistryChallenge.lean`) |
| --- | --- |
| Section 3 (tree norm) | `Talagrand.sampled_lp` |
| Theorem 1.1, Section 4 Step 3 | `Talagrand.branch_dual_l1` |
| Lemma 3.2(3) | `Talagrand.separable_schur_generators` |
| Theorem 1.1 (non-embeddability, `1 ≤ p < ∞`) | `Talagrand.independent_and_aligned`, `Talagrand.lebesgue_nonembedding` |
| Theorem 1.2 (necessity for non-purely-atomic `σ`-finite `μ`) | `Talagrand.exact_submeasure`, `Talagrand.uniform_coordinate`, `Talagrand.sigma_finite_nonembedding` |

Thirty-four additional unconditional theorems in `Talagrand/` prove the exact finite-support subtree-maxima tree norm (`finite_tree_norm`), disjoint-cover characterization of pure atomicity (`purelyAtomic_iff_disjoint`), bidual level-moment bounds (`bidual_sample`, `level_moment`), and **Proposition 8.2** single-marginal weak-star concentration and bounded-continuous weak convergence (`marginal_concentration`, `marginal_law`). The measure-algebra Baire-category rearrangement proof (**Lemma 2.1**, **Theorem 1.4**, **Theorem 1.5**, **Lemma 8.1**), proving `E_p*` itself is separable Schur (**Lemma 3.1**, **Lemma 3.2(1)–(2)**, **Lemma 3.3**), the `p = ∞` endpoint, purely atomic sufficiency of **Theorem 1.2**, **Theorem 1.3**, **Conjecture 9.1**, and **Appendix A** are outside this formalization and recorded explicitly in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

Run `bash scripts/check.sh` with pinned Lean and Mathlib `v4.35.0` to build and verify all `42` named axiom reports (`PrintAxioms.lean`). Run `lake comparator --config=comparator.json` to compare all `8` standalone headline statements and solutions (`RegistryChallenge.lean`, 143 lines, carries `8` deliberate statement-side `sorry` placeholders; all `18` proof modules under `Talagrand.lean`, `Talagrand/*`, and `RegistrySolution.lean` have zero `sorry` and zero custom axioms). [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv) · [Proof notes](AUDIT_NOTES.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
