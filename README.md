# Fermionic Gaussian entanglement from a single occupation basis: signed-count reconstruction and sharp statistical limits

**Ali Reza Motavalli** · Independent researcher · [ORCID](https://orcid.org/0009-0002-7640-125X)

[Read the preprint](FermionicOccupation.pdf) · [LaTeX source](FermionicOccupation.tex) · [Reproducibility archive](FermionicOccupation-reproducibility.zip) · [Verification scope](VERIFICATION.md)

## Overview

The paper establishes finite reconstruction of partial-time-reversal logarithmic negativity for number-conserving fermionic Gaussian states from ordinary occupations in a single fixed basis. A signed charge polynomial encodes the relevant real-rooted determinant; the manuscript explicitly relates this representation to the prior twisted characteristic polynomial of Matsuda and Gong.

For a fixed number of modes and cut, the mixed-state minimax expected absolute error with independent copies and ideal occupation readout is of order N^(-1/m). Under arbitrary fixed known invertible binary readout, a cut-dependent bad-site count R determines the sharp exponent 1/(m+R). An explicit floored polynomial integral estimator attains the rate, with a dimension-uniform global upper prefactor, finite deterministic quadrature and quantitative robustness to a supplied calibration error envelope.

Under a pure Slater promise of known particle number, the active cut particle rank r and a two-sided noisy-site bottleneck B determine the sharp rate N^(-1/[2(r+B)]). At nontrivial particle number, erasures preserve pure-state identification exactly when all erased sites are on one side of the cut. An explicit polynomial estimator attains the corresponding rates. The manuscript also establishes local ideal charge-only strata and contrasts the fixed-basis experiment with root-N covariance estimation using global Gaussian mixing. A paired Gaussian example shows that without number conservation identical occupation laws need not determine negativity.

The claims concern the specified measurement models and calibrated channels, not all quantum measurements or a proof of arbitrary paired-state identification.

## Reproducibility and status

The research preprint has not undergone journal peer review. Its mathematical and statistical proofs are written in the manuscript. A separately checked Lean module verifies nine finite algebraic declarations used in the determinant-pencil and response-inversion calculations. It does not constitute end-to-end machine verification of the principal theorems. The reproducibility archive contains the exact TeX source, Lean module, pinned dependency metadata, a portable replay script, strict compilation and native kernel replay receipts, and a SHA-256 manifest. See [VERIFICATION.md](VERIFICATION.md).

The author's contributions include problem selection, critical interrogation of intermediate arguments and direction of solution strategies, emphasizing the role of symmetry. OpenAI ChatGPT assisted with mathematical development, formalization, computation and drafting; Google Gemini assisted with mathematical critique and refinement.

Citation information is provided in [CITATION.cff](CITATION.cff). Original manuscript and proof sources are provided under [CC BY 4.0](LICENSE).
