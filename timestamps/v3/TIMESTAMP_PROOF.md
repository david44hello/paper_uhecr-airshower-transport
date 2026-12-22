# Cryptographic Timestamp Proof — paper_uhecr-airshower-transport (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_uhecr-airshower-transport (v3)`
- **Proof Package Generated:** `2026-12-22 15:47:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d87b6b64e706fb37c4e227d72eec779c0cbca31050d65c025ee89c1c7e1b66b4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:47:03 UTC** (signed by DigiCert, serial `0x7DE3B33B35117E863DB8BE693907170C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:47 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `uhecr_airshower_transport_v3.pdf` | 810,559 | `445ed731e9cc9c13a73b651c3b918b72ed875a077c41133e51f657e143fdb27d` |
| `uhecr_airshower_transport_v3.tex` | 93,424 | `bd3fa16899a9349f416496ee35d421abffcdd7069c75a12b0e5ece060a8374bc` |
| `uhecr_airshower_transport_v3_source.zip` | 190,890 | `ba98df0f09346efd218555d43edeb2f9d7a59b0f6755241e3df1f06b3ee3a6fd` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d87b6b64e706fb37c4e227d72eec779c0cbca31050d65c025ee89c1c7e1b66b4`) at **`2026-12-22 15:47:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `uhecr_airshower_transport_v3.pdf.tsr` certifies `uhecr_airshower_transport_v3.pdf` (SHA-256 `445ed731e9cc9c13a73b651c3b918b72ed875a077c41133e51f657e143fdb27d`) at **`2026-12-22 15:47:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d87b6b64e706fb37c4e227d72eec779c0cbca31050d65c025ee89c1c7e1b66b4`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `uhecr_airshower_transport_v3.pdf.ots` certifies `uhecr_airshower_transport_v3.pdf` (SHA-256 `445ed731e9cc9c13a73b651c3b918b72ed875a077c41133e51f657e143fdb27d`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25531921
- **GitHub:** https://github.com/david44hello/paper_uhecr-airshower-transport/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25531921`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_uhecr-airshower-transport/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_uhecr-airshower-transport`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_uhecr-airshower-transport (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `uhecr_airshower_transport_v3.pdf` and `uhecr_airshower_transport_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
