# Proof notes for the frozen v1.00 paper

## Mathematical objects in Lean

A dyadic tree node (`Talagrand.Node`) is a nonempty finite `List Bool`. An admissible sample
(`Talagrand.admissible`) selects at most one descendant of each prefix at a common positive level
`n ≥ 1`. The primal space `Talagrand.Ep 𝕜 p` is the closed linear span of the coordinate columns
inside `lp (Fiber 𝕜 p) ∞` (the supremum over admissible finite `ℓᵖ` level samples). On finite
support, `Talagrand.finite_tree_norm` proves this equals the supremum over levels of the `ℓᵖ` norm
of subtree maxima. The dual `Talagrand.EpDual 𝕜 p` is Mathlib's actual continuous dual
`StrongDual 𝕜 (Ep 𝕜 p)` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`).

Weak compactness (`weakCompact`) uses Mathlib's weak topology `toWeakSpace 𝕜 E`; conditional weak
compactness (`condCompact`) tests sequential weak-Cauchy subsequences against all `StrongDual 𝕜 E`;
and strong generation (`generated`) requires a single scalar dilation `n • G` within norm error `ε`
(handling nonconvex generators directly).

## Proof mechanism and scope notes

- **Theorem 1.1 (`lebesgue_nonembedding`, `independent_and_aligned`, `branch_dual_l1`, `sampled_lp`):**
  The Lean proof establishes the exact finite-exponent non-embeddability conclusion of Theorem 1.1
  for all `1 ≤ p < ∞` over `ℝ` or `ℂ` and arbitrary-density targets `Z` via diagonal escape (as
  noted in Section 1 of the paper). Circle multiplication of an interval variable and binary ball
  labels controls pairwise collision probabilities via Haar measure, while `sampled_lp` bounds the
  norm off collisions; statistical independence of rows is not needed. The paper's measure-algebra
  Baire-category rearrangement group proof (`Lemma 2.1`, `Theorem 1.4`, `Theorem 1.5`, `Lemma 8.1`)
  sits outside this formalization.
- **Lemma 3.2(3) (`separable_schur_generators`):** Proved unconditionally for every separable
  Banach space with the Schur property displayed as an explicit hypothesis; showing `E_p*` itself
  satisfies separability and the Schur property (`Lemma 3.1`, `Lemma 3.2(1)–(2)`, `Lemma 3.3`) sits
  outside this formalization.
- **Theorem 1.2 (`exact_submeasure`, `uniform_coordinate`, `sigma_finite_nonembedding`, `purelyAtomic_iff_disjoint`):**
  Proves the full necessity direction `(2)/(3) ⇒ (4)` for every non-purely-atomic `σ`-finite
  measure `μ` on an arbitrary measurable space by extracting an atomless finite-measure piece,
  applying Sierpiński bisection to obtain a uniform `[0,1]` coordinate, and extending zero outside
  the piece into `Lp (EpDual 𝕜 p) 1 μ`. Purely atomic sufficiency `(4) ⇒ (1)` (`Proposition A.1`)
  sits outside this formalization.
- **Proposition 8.2 (`bidual_sample`, `level_moment`, `marginal_concentration`, `marginal_law`):**
  Proves the bidual level-moment bound, cylindrical weak-star concentration on finite test families,
  and bounded-continuous weak convergence on the closed unit ball of `EpDual 𝕜 p` in `Talagrand/`.
