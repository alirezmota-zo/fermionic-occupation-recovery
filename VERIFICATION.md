# Verification and reproducibility

The exact mathematical manuscript is in [FermionicOccupation.pdf](FermionicOccupation.pdf); [FermionicOccupation.tex](FermionicOccupation.tex) is its source. The preprint contains written analytic proofs and is not journal peer reviewed.

## Finite algebra

The accompanying `FermionicPencil.lean` module in the [reproducibility archive](FermionicOccupation-reproducibility.zip) passed strict Lean compilation with warnings as errors and native kernel replay on Lean 4.34.1 (compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. Fresh replay of the portable script produced byte-identical output receipts.

The nine verified declarations are:
- `square_completion`, `unsigned_difference` (finite matrix-square identities, Section 3);
- `root_pencil`, `cut_involution`, `signed_pencil`, `unsigned_pencil`, `signed_det` (pencil and determinant algebra, Sections 2–3);
- `inverse_response_zero`, `inverse_response_one` (rational binary-response inversion, Section 4).

The individual axiom outputs report only the ordinary axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` occurs. This verifies the listed finite algebra, not end-to-end fermionic Fock semantics, positivity and determinant comparisons, integrals, minimax and estimator proofs, calibration robustness, pure-state identification or probe results. Those are written proofs in the manuscript.

## Replay and integrity

Extract the reproducibility archive and follow its README. The script expects a pinned, already-built Mathlib checkout and the required Lean and native checker binaries on PATH; it performs no downloads or installation. The Mathlib dependency manifest and the Lean toolchain are included, but external libraries and compiled objects are not.

The root SHA-256 manifest covers the PDF, TeX, reproducibility archive and public metadata. The archive has a separate manifest covering its source and receipt members.
