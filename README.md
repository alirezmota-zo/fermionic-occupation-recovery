# Fermionic Gaussian entanglement from a single occupation basis: signed-count reconstruction and sharp statistical limits

**Lean supplement of 27 December 2026.** [Occupation probabilities, positivity and the determinant law](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript and its archived proof files are unchanged.

**Ali Reza Motavalli** · Independent researcher · [ORCID](https://orcid.org/0009-0002-7640-125X)

[Read the preprint](FermionicOccupation.pdf) · [LaTeX source](FermionicOccupation.tex) · [Reproducibility archive](FermionicOccupation-reproducibility.zip) · [Verification scope](VERIFICATION.md)

Unrefereed preprint, 25 December 2026. Revised 26 December 2026.

## Overview

The paper establishes finite reconstruction of partial-time-reversal logarithmic negativity for number-conserving fermionic Gaussian states from ordinary occupations in a single fixed basis. A signed charge polynomial encodes the relevant real-rooted determinant; the manuscript explicitly relates this representation to the twisted characteristic polynomial of Matsuda and Gong.

For a fixed number of modes and cut, the mixed-state minimax expected absolute error with independent copies and ideal occupation readout is of order N^(-1/m). Under arbitrary fixed known invertible binary readout, a cut-dependent bad-site count R determines the sharp exponent 1/(m+R). An explicit floored polynomial integral estimator attains the rate, with a dimension-uniform global upper prefactor, finite deterministic quadrature and quantitative robustness to a supplied calibration error envelope.

Under a pure Slater promise of known particle number, the active cut particle rank r and a two-sided noisy-site bottleneck B determine the sharp rate N^(-1/[2(r+B)]). At nontrivial particle number, erasures preserve pure-state identification exactly when all erased sites are on one side of the cut. An explicit polynomial estimator attains the corresponding rates. The manuscript also establishes local ideal charge-only strata and contrasts the fixed-basis experiment with root-N covariance estimation using global Gaussian mixing. A paired Gaussian example shows that without number conservation identical occupation laws need not determine negativity.

The claims concern the specified measurement models and calibrated channels, not all quantum measurements or a proof of arbitrary paired-state identification.

## Reproducibility and status

The research preprint has not undergone journal peer review. Its mathematical and statistical proofs are written in the manuscript. A separately checked Lean module verifies nine finite algebraic declarations used in the determinant-pencil and response-inversion calculations. It does not constitute end-to-end machine verification of the principal theorems. The reproducibility archive contains the exact TeX source, Lean module, pinned dependency metadata, a portable replay script, strict compilation and native kernel replay receipts, and a SHA-256 manifest. See [VERIFICATION.md](VERIFICATION.md).

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies. The author emphasized the role of symmetry.

OpenAI ChatGPT assisted with mathematical development, formalization, computation and drafting. In the original study, Google Gemini assisted with mathematical critique and refinement.

Citation information is provided in [CITATION.cff](CITATION.cff). Original manuscript and proof sources are provided under [CC BY 4.0](LICENSE).

## Revision of 26 December 2026

The mixed and pure lower bounds use the signed-cycle mechanism of [Urschel et al., Lemma 2](https://proceedings.mlr.press/v70/urschel17a/urschel17a.pdf#page=5). Here the occupation diagonal approaches the cut projection, and the readout channels control the rare-cell probabilities. The pure-state reduction uses the charge-spectrum relation of [Song et al., supplementary equations (2.4)–(2.8)](https://arxiv.org/pdf/1109.1001#page=36).

The theorem statements and Lean sources are unchanged. The accompanying receipts document the original checks. The editorial revision was prepared with OpenAI Codex.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
