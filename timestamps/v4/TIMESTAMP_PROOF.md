# Cryptographic Timestamp Proof — paper_uhecr-airshower-transport (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_uhecr-airshower-transport (v4)`
- **Proof Package Generated:** `2026-12-27 03:24:02 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `610dafdafac1ebe5b39777a45ca28c8e484485480de5d893471fb8009a6a4870`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 03:23:56 UTC** (signed by DigiCert, serial `0x0521A5BFE97EC238A56969C914B69BB6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 03:23 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `uhecr_airshower_transport_v4.pdf` | 809,652 | `2bce3adda3d380d7c68452dc88ef508041658f10a3e6e5ba13abad1ffa828a86` |
| `uhecr_airshower_transport_v4.tex` | 93,022 | `bfb258263ac29b73e8212eb20c8b13cfb07b4ef59bc37ae4ace7355f2adfeeff` |
| `uhecr_airshower_transport_v4_source.zip` | 190,658 | `7ac1adb8ec3ff62e7ef2429778acf1e0b21f0c0aa3a823cec3919bb1ac4700c6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `610dafdafac1ebe5b39777a45ca28c8e484485480de5d893471fb8009a6a4870`) at **`2026-12-27 03:23:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `uhecr_airshower_transport_v4.pdf.tsr` certifies `uhecr_airshower_transport_v4.pdf` (SHA-256 `2bce3adda3d380d7c68452dc88ef508041658f10a3e6e5ba13abad1ffa828a86`) at **`2026-12-27 03:23:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `610dafdafac1ebe5b39777a45ca28c8e484485480de5d893471fb8009a6a4870`) — **Pending Bitcoin confirmation — submitted 2026-12-27 03:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `uhecr_airshower_transport_v4.pdf.ots` certifies `uhecr_airshower_transport_v4.pdf` (SHA-256 `2bce3adda3d380d7c68452dc88ef508041658f10a3e6e5ba13abad1ffa828a86`) — **Pending Bitcoin confirmation — submitted 2026-12-27 03:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25674274
- **GitHub:** https://github.com/david44hello/paper_uhecr-airshower-transport/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25674274`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_uhecr-airshower-transport/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_uhecr-airshower-transport`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_uhecr-airshower-transport (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `uhecr_airshower_transport_v4.pdf` and `uhecr_airshower_transport_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
