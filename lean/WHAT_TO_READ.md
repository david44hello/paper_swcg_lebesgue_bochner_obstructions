# Nonembedding of Bochner spaces of Talagrand duals

Take real or complex scalars, 1 ≤ p < ∞, and a sigma-finite positive
measure μ that is not purely atomic. Then L¹(μ, Eₚ*) admits no continuous
linear embedding bounded below by a positive constant into a strongly
weakly compactly generated (SWCG) or strongly conditionally weakly compactly
generated (SCWCG) Banach space. Eₚ* denotes the continuous dual of the
p-Talagrand space.

The single comparison is [Talagrand.sigma_finite_nonembedding](Talagrand/Transfer.lean).
It proves (2) ⇒ (4) and (3) ⇒ (4) of [Theorem 1.2](https://doi.org/10.5281/zenodo.24918232)
by contraposition. This includes a mixture of atomic and atomless parts.
The converse for purely atomic measures and the endpoint p = ∞ are separate.

## From an arbitrary measure to the interval

1. **Find a finite piece.** In Lean, a purely atomic measure admits a
   countable cover by measurable atoms of finite positive mass, up to a
   null set. [PureCover](Talagrand/PureCover.lean) proves the equivalent
   disjoint version. If this fails, [Atomic](Talagrand/Atomic.lean) finds an
   atomless piece of finite positive mass. Restrict and normalize on it.
2. **Build a uniform coordinate.** For a splittable finite measure and a
   measurable set S, `exact_submeasure` realizes every mass from 0 to μ(S)
   by a measurable subset of S. On a splittable probability space,
   `uniform_coordinate` gives a measurable real-valued function whose
   pushforward is Lebesgue measure restricted to [0,1]. The conclusion
   concerns equality of measures. It does not require pointwise surjectivity.
3. **Transfer the obstruction.** Pullback along this coordinate followed by
   extension by zero multiplies the L¹ norm by the mass of the chosen piece.
   A bounded-below map on the whole space would therefore give one on the
   interval. [Obstruction](Talagrand/Obstruction.lean) rules this out for
   1 ≤ p < ∞ via an array with ℓ¹ rows and weakly null late diagonals.

## Supporting statements

The elementary sample estimate and the isometry along a single branch
also allow p = ∞. The finite-support subtree-maxima formula
`finite_tree_norm` assumes 1 ≤ p < ∞. The separable Schur lemma assumes
the Schur property and concludes SWCG and SCWCG separately. Its proof
constructs one norm-compact generator for both. The library does not prove
that Eₚ* itself is separable Schur.

See the [claim map](CLAIM_MAP.tsv) for all 42 named theorems and the
[proof notes](AUDIT_NOTES.md) for the tree model and limits of the result.

## Verification

From `lean/`, run `bash scripts/check.sh` with Lean and Mathlib 4.35.0.
With Comparator installed, use `lake comparator --config=comparator.json`.
The challenge has one intentional placeholder. The library and solution
have none. The 42 mapped theorems depend only on `propext`, `Classical.choice`
and `Quot.sound`. A separate probe checked 44 declarations, including a
generated congruence lemma (`Talagrand.Ep.congr_simp`) and a
probability-measure instance (`Talagrand.instIsProbabilityMeasureRealIntervalMeasure`).

The revised build passed with warnings and zero errors. Comparator accepted
`Talagrand.sigma_finite_nonembedding` in standard, external NanoDa 0.4.32
and paranoid modes.

The unchanged library export contains 40,616 records. All seven export
checker runs passed. The replay script runs Lean default and paranoid modes,
lean4lean, bundled NanoDa, con-leche and con-ron. Standalone NanoDa 0.4.32
ran separately on the same export. It reported a diagnostic while printing
axioms and no typechecking errors. The two NanoDa runs use one implementation.
