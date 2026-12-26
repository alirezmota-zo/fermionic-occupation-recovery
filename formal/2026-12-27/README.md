# Occupation probabilities, positivity and the determinant law

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For a positive semidefinite density matrix satisfying the balanced number-conserving Wick rule, the occupation projectors give the determinant probabilities, the signed and unsigned cut formulas and exact cells. A separate continuity argument gives normalized nonnegative determinant cells for positive contractions, including singular endpoints.

## Positivity of the exterior lift

`GaussianPositive` shows that for any positive semidefinite one-body matrix L, its exterior lift is positive semidefinite on the full finite occupation space. The proof writes L as BᴴB. In the sector of particle number k the corresponding matrix of minors is a Gram matrix divided by k!. The sum over ordered k-tuples includes tuples with repeated indices, whose determinants vanish. Summing the sectors gives positivity of the entire matrix.

For 0 ≤ C ≤ I with I − C invertible, `gaussian_positive` applies this result to L = C(I − C)⁻¹. Together with `gaussian_normalized` this gives a positive semidefinite trace-one matrix in the manuscript’s exterior formula.

## Signed-cycle contrasts

For n ≥ 3, take an arbitrary real diagonal and an n-cycle with constant edge weight −t. Flip one undirected edge. Every proper principal minor remains unchanged. For each exact occupied set S the changed determinant cell minus the original one is 4 tⁿ (−1)^(n−|S|). This covers both parities of n. Setting t = bu selects the initially negative edge convention. The Born-probability version assumes positive semidefinite states satisfying the balanced Wick rule with the indicated covariances.

The determinant expansion gives the proper-minor conclusion directly. The signed-cycle construction is due to [Urschel, Brunel, Moitra and Rigollet, Lemma 2](https://arxiv.org/pdf/1703.00539#page=8). Equation (3) there displays magnitude 2αⁿ. In the difference here each of the two oriented cycles contributes 2tⁿ before the row signs are applied, giving magnitude 4|t|ⁿ. `CycleImports` adapts the permutation, determinant and rotation lemmas in the author’s [pure Gaussian verification files](https://github.com/alirezmota-zo/pure-gaussian-marginal-reconstruction/tree/820ffe39a8341836e48fc80e1fc5cd0900bdf363/formal/2026-12-27). `CycleContrast` allows row weights and diagonal shifts. `CycleCells` treats principal minors and complete occupation events.

## Strict interior and the density matrices

`CyclePhysical` uses a set A of sites, b > 0 and a real perturbation k with kᵢ < −2b on A and kᵢ > 2b off A. Put 1_A(i) + u kᵢ on the diagonal and −bu on each cycle edge, then reverse one edge for the second matrix. The theorem `OccupationCycle.physical_pair` gives c > 0 and ε > 0 independent of the edge. For 0 < u < ε, both complexified matrices M satisfy cu I ≤ M ≤ (1 − cu) I. The proof bounds the two off-diagonal entries in each row. Pairwise disjoint spectral intervals are unnecessary for these inequalities.

Each exterior-lift density from M is positive semidefinite with trace one. Its occupation probabilities follow from the diagonal formula. Their difference between the two densities is 4(bu)ⁿ(−1)^(n−|S|) for every S, without a Wick assumption on these diagonals.

## Sign gauges and the bipartite cycle

For a finite simple graph, every assignment of real signs to edges can be written as the products of endpoint signs exactly when the graph is a forest. `ForestGauge` proves this equivalence by separating the two components created when a bridge is removed. `ForestMatrices` shows that two real symmetric matrices supported off the diagonal on a common forest, with the same diagonal and equal absolute entries, are conjugate by a diagonal sign matrix. Their determinants agree.

`CycleForests` and `CycleMinors` cut a cyclic ordering at an omitted label. For the symmetric cycle, `proper_cycle_gauge` gives a sign conjugation on each proper principal submatrix, allowing arbitrary edge sign changes. The earlier determinant expansion in `CycleCells` treats the single-edge contrast directly.

For the bipartite construction, take the cyclic shift P sending column j to row j + 1 modulo n and P′ obtained by reversing the sign of one shift entry. For n ≥ 2, every proper square submatrix of I + P or I + P′ has at most one nonzero determinant term. The corresponding absolute minors agree, including for different row and column sets. `ShiftedFull` proves that the full determinants are 1 + (−1)^(n−1) and 1 − (−1)^(n−1), respectively. One vanishes and the other equals two. These finite matrix results address the signed-cycle arguments adapted from Urschel, Brunel, Moitra and Rigollet, Lemma 2. The Slater-state normalization, singular-value and negativity gaps, and statistical lower bounds require further arguments.

## Scope

When I − C is singular the continuity proof concerns the determinant probabilities only. Identifying the full covariance of the exterior lift, the off-diagonal Wick identities, the partial-time-reversal spectrum, the two-mode construction, noisy calibration and risk remain separate.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build including `Mathlib.Analysis.Matrix.Order`, `Mathlib.GroupTheory.Perm.Fin`, `Mathlib.Combinatorics.SimpleGraph.Acyclic` and `Mathlib.Tactic.Push` and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 101 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in FermionicFock GaussianPositive CycleImports CycleContrast CycleCells CyclePhysical ForestGauge ForestMatrices CycleForests CycleMinors ShiftedFull
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v CyclePhysical
leanchecker --fresh -v ShiftedFull
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
