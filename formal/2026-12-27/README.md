# Occupation probabilities and the determinant law

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For a positive semidefinite density matrix satisfying the balanced number-conserving Wick rule, the occupation projectors give the determinant probabilities, the signed and unsigned cut formulas and exact cells. A separate continuity argument gives normalized nonnegative determinant cells for positive contractions, including singular endpoints.

## Scope

The contraction argument proves a probability law. Full positivity of the exterior lift, its off-diagonal Wick identities, the partial-time-reversal spectrum, the forest characterization, noisy calibration and risk remain outside this module.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 40 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in FermionicFock
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v FermionicFock
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
