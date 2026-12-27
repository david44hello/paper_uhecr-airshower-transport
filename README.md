# Cosmic-Ray Air Showers Rule Out Pure Protons Above Five Quintillion Electron Volts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/RMNZW.YRYAG  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25674274  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327494  
**Hexagon Math:** https://hexagonmath.org/2612.05132

## Abstract

On the 56-element simplex of nuclear masses, the variance of the shower-maximum depth X_max is unchanged by additive hadronic depth shifts and is concave in the mass weights. That concavity gives closed-form upper bounds on the proton fraction of ultra-high-energy cosmic rays (10^17.7–10^20.2 eV). Because additive shifts cancel out, these bounds avoid both the ±20–35 g cm⁻² spread in mean depth ⟨X_max⟩ across post-LHC simulators and the 30–60% shortfall of simulated muons on the ground (the Muon Puzzle). On the May 2026 Pierre Auger fluorescence data (58,453 events), these variance cones rule out pure protons above 10^18.7 eV at 10.94σ conservative (11.57σ calibrated) across all five post-LHC models, and keep protons below 16.7% at 10^19.15 eV and below 17.3% at 10^19.71 eV. Inside a linear cascade polytope for arbitrary extragalactic sources rather than power-law templates, the same bounds cut upper limits on high-rigidity luminosity, and in a modeled design benchmark next-generation neutrino detectors lower multi-messenger blindness by 66.5%.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_uhecr-airshower-transport/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 38 checked statements (including all eight main mathematical theorems of Section 2: Theorems 2.1, 2.3, 2.4, 2.5(1)–(2), 2.6, 2.7, 2.9, and 2.10) are proved under their stated hypotheses using only Lean's three standard axioms. For the cross-section bound in Theorem 2.4(2), Lean assumes the comparison used in the paper's own proof. The pure-proton variance floor with `s_min = 0` must be at most the observed variance (`hv`), and Lean proves the probabilistic floor separately. The conditions of the model enter as hypotheses: nonnegative transport coefficients, positive event counts and flux uncertainties, a flux uncertainty that does not grow with the counts and does not shrink with the systematic floor, positive probability of each occupied bin, finite second moments in Theorem 2.7, and species means that strictly fall (depth) and strictly rise (log surface signal) with ln A. For tied samples, Theorem 2.7 uses a mid-rank extension of the Gideon–Hollister coefficient (`Defs/Hybrid.lean`). The chi-bar-squared and Berger IUT calibration remarks and the empirical Pierre Auger data analyses and numerical results of Sections 3–7 are not formalized in Lean.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_uhecr-airshower-transport/

## Contents

- `paper/uhecr_airshower_transport_v4.pdf`: the paper (v4, 20 pages).
- `paper/uhecr_airshower_transport_v4.tex`: its LaTeX source.
- `paper/figures/fig1_proton_ceiling_landscape.pdf, paper/figures/fig2_variance_cone_and_hybrid.pdf, paper/figures/fig3_cascade_polytope.pdf, paper/figures/fig4_observatory_codesign.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v2/SHA256SUMS.txt) (36 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:37:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v2_supplements`** — [`timestamps/v2_supplements/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v2_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2_supplements/SHA256SUMS.txt`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v2_supplements/SHA256SUMS.txt) (1 file: source archive) | RFC 3161 (DigiCert): `2026-12-20 17:41:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:47:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_uhecr-airshower-transport/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 03:23:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981787** (`2026-12-27 03:55:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
