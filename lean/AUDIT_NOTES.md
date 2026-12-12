# Proof notes for the frozen v1.00 paper

## Mathematical objects in Lean

A dyadic tree node (`Talagrand.Node`) is a nonempty finite `List Bool`. An admissible sample
(`Talagrand.admissible`) selects at most one descendant of each prefix at a common positive level
`n ≥ 1`. The primal space `Talagrand.Ep 𝕜 p` is the closed linear span of the coordinate columns
inside `lp (Fiber 𝕜 p) ∞` (the supremum over admissible finite `ℓᵖ` level samples). For 1 ≤ p < ∞ on finite
support, `Talagrand.finite_tree_norm` proves this equals the supremum over levels of the `ℓᵖ` norm
of subtree maxima. The dual `Talagrand.EpDual 𝕜 p` is Mathlib's actual continuous dual
`StrongDual 𝕜 (Ep 𝕜 p)` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`).

Weak compactness (`weakCompact`) uses Mathlib's weak topology `toWeakSpace 𝕜 E`. Conditional weak
compactness (`condCompact`) tests sequential weak-Cauchy subsequences against all `StrongDual 𝕜 E`.
Strong generation (`generated`) requires a single scalar dilation `n • G` within norm error `ε`
(handling nonconvex generators directly).

## Scope of Theorem 1.2

Take real or complex scalars, 1 ≤ p < ∞, and a sigma-finite positive
measure μ that is not purely atomic. Then L¹(μ, Eₚ*) admits no continuous
linear embedding bounded below by a positive constant into a strongly
weakly compactly generated (SWCG) or strongly conditionally weakly compactly
generated (SCWCG) Banach space. Eₚ* denotes the continuous dual of the
p-Talagrand space.

The library proves the interval obstruction by diagonal escape and
collision bounds for Haar measure on the circle. The paper also discusses
a measure-algebra rearrangement argument. Lean uses the diagonal proof.
The transfer to a sigma-finite measure uses division inside a measurable
set and a coordinate with the required pushforward law. See the
[guide](WHAT_TO_READ.md) for these steps.

The separately stated generator theorem for separable Schur spaces
concludes SWCG and SCWCG. Its proof supplies the same compact set for both.
See the [claim map](CLAIM_MAP.tsv) for the distinctions between the
supporting results, the single comparison and claims outside Lean.
