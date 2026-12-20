# Cosmic-Ray Air Showers Rule Out Pure Protons Above Five Quintillion Electron Volts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged; first version December 17, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25457065](https://doi.org/10.5281/zenodo.25457065) · [Zenodo (latest version): 10.5281/zenodo.25327494](https://doi.org/10.5281/zenodo.25327494)

This repository contains the frozen manuscript (`v2`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Cosmic-Ray Air Showers Rule Out Pure Protons Above Five Quintillion Electron Volts*.

## Summary

On the `56`-element simplex of nuclear masses, the variance of the shower-maximum depth `X_max` is unchanged by additive hadronic depth shifts and is concave in the mass weights, yielding closed-form upper bounds on the proton fraction of ultra-high-energy cosmic rays (`10^17.7–10^20.2 eV`) that bypass both the `±20–35 g cm⁻²` spread in mean depth across post-LHC simulators and the `30–60%` ground-muon shortfall (the Muon Puzzle). On the May 2026 Pierre Auger fluorescence data (`58,453` events), these variance cones rule out pure protons above `10^18.7 eV` at `10.94σ` conservative (`11.57σ` calibrated) across all five post-LHC models and keep protons below `16.7%` at `10^19.15 eV` and below `17.3%` at `10^19.71 eV`. Inside a linear cascade polytope for arbitrary extragalactic sources, the same bounds tighten high-rigidity luminosity ceilings, and in a modeled co-design benchmark next-generation neutrino detectors reduce multi-messenger blindness by `66.5%`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/uhecr_airshower_transport_v2.pdf` | Frozen `v2` manuscript PDF (20 pages, MD5 `3eab426d5d496a78cd5a4fdd3b80045c`) |
| `paper/uhecr_airshower_transport_v2.tex` | Public LaTeX source for `v2` (MD5 `80bb091f6a927f7b94c88c96e3f10d18`) |
| `paper/figures/` | Four publication figure PDFs (`fig1_proton_ceiling_landscape.pdf`, `fig2_variance_cone_and_hybrid.pdf`, `fig3_cascade_polytope.pdf`, `fig4_observatory_codesign.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`38` mapped declarations across `19` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`1B` — `38` unconditional declarations across `38` mapped rows of `42` total rows, `0` custom axioms, `0` cited axioms; chi-bar-squared calibration, intersection-union conservativeness, and Sections 3–7 data analyses remain in paper):** The main results (Theorems 2.1, 2.3, 2.4, 2.5(1)–(2), 2.6, 2.7, 2.9, and 2.10) are verified in Lean 4 using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked with `lake comparator` using `nanoda 0.4.32`. The chi-bar-squared calibration of the orthant statistic and its use across models, together with the data analyses and numerical results of Sections 3–7, are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (36 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:37:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v2_supplements`** — [`timestamps/v2_supplements/TIMESTAMP_PROOF.md`](timestamps/v2_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2_supplements/SHA256SUMS.txt`](timestamps/v2_supplements/SHA256SUMS.txt) (1 file: source archive) | RFC 3161 (DigiCert): `2026-12-20 17:41:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
