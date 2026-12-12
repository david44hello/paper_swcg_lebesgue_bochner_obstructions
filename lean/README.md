# Nonembedding of Bochner spaces of Talagrand duals

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_swcg_lebesgue_bochner_obstructions).

Take real or complex scalars, 1 ≤ p < ∞, and a sigma-finite positive
measure μ that is not purely atomic. Then L¹(μ, Eₚ*) admits no continuous
linear embedding bounded below by a positive constant into a strongly
weakly compactly generated (SWCG) or strongly conditionally weakly compactly
generated (SCWCG) Banach space. Eₚ* denotes the continuous dual of the
p-Talagrand space.

Only the necessity direction of Theorem 1.2 is compared. The [proof guide](WHAT_TO_READ.md)
explains how a finite piece of the measure space gives the obstruction.

## How to verify

Install Lean through elan, Python 3, ripgrep and GNU Coreutils. From this
directory run

```sh
bash scripts/check.sh
```

The script checks the hashes, builds the project and audits the 42 named
theorems in the claim map. The expected last line is

```text
Verified 42 named axiom reports, including 1 compared declaration.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
