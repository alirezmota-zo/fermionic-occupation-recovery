# Occupation probabilities, positivity and the determinant law

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For a positive semidefinite density matrix satisfying the balanced number-conserving Wick rule, the occupation projectors give the determinant probabilities, the signed and unsigned cut formulas and exact cells. A separate continuity argument gives normalized nonnegative determinant cells for positive contractions, including singular endpoints.

## Positivity of the exterior lift

`GaussianPositive` shows that for any positive semidefinite one-body matrix L, its exterior lift is positive semidefinite on the full finite occupation space. The proof writes L as BᴴB. In the sector of particle number k the corresponding matrix of minors is a Gram matrix divided by k!. The sum over ordered k-tuples includes tuples with repeated indices, whose determinants vanish. Summing the sectors gives positivity of the entire matrix.

For 0 ≤ C ≤ I with I − C invertible, `gaussian_positive` applies this result to L = C(I − C)⁻¹. Together with `gaussian_normalized` this gives a positive semidefinite trace-one matrix in the manuscript’s exterior formula.

## Scope

When I − C is singular the continuity proof concerns the determinant probabilities only. The off-diagonal Wick identities, the partial-time-reversal spectrum, the forest argument, noisy calibration and risk remain separate.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build including `Mathlib.Analysis.Matrix.Order` and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 46 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in FermionicFock GaussianPositive
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v GaussianPositive
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
