<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems use Lean's three standard axioms and take no theorem from the literature as a hypothesis. For the cross-section bound in Theorem 2.4(2), Lean assumes the comparison used in the paper's own proof. The pure-proton variance floor with `s_min = 0` must be at most the observed variance (`hv`), and Lean proves the probabilistic floor separately.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_uhecr-airshower-transport/
<!-- LIVE-LINKS-END -->

# Lean proofs: shift-immune air-shower variance cones, conditional variance bounds and linear cascade polytopes for ultra-high-energy cosmic rays

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_uhecr-airshower-transport).

This folder proves in Lean 4, with Lean's mathematical library, the mathematical results of Section 2 of the paper: the additive-shift invariance of the mixture variance (Theorem 2.1), the concave-minimization proton ceiling with its closed form, its multi-model maximum and its width monotonicity (Theorem 2.3), the zero-mean-depth bound and the conditional first-interaction inequality (Theorem 2.4), the detector-folded histogram cone (Theorem 2.5), the mean-only twins (Theorem 2.6), the shift- and signal-scale-immune hybrid statistics with the law of total covariance and the energy-noise identity (Theorem 2.7), the linear cascade polytope with Farkas duality and the Charnes–Cooper program (Theorem 2.9), and the monotone conic contraction of the co-design benchmark (Theorem 2.10). They are proved from Lean's three standard axioms, with no other axiom, no cited result and no computer check assumed. The chi-bar-squared law of the orthant statistic, the data analyses and the numerical results of Sections 3–7 are not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 38 distinct declarations across 38 mapped rows (4 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
