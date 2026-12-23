# Cryptographic Timestamp Proof — paper_swcg_lebesgue_bochner_obstructions (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_swcg_lebesgue_bochner_obstructions (v3)`
- **Proof Package Generated:** `2026-12-23 03:23:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1e9c084b84e1fc62f53bbdeca855de46a86ca14912bb98a811270e1e66d80119`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:23:13 UTC** (signed by DigiCert, serial `0x0257A1F4F5CF33B2D1E9A72E4E2FF4D9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:23 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_frozen.pdf` | 703,281 | `754b6540ec6f016fa92731485ec328d883aa088b6e8b49f7693086fac88799e0` |
| `Goel_SWCG_Lebesgue_Bochner_obstructions_v3.tex` | 98,537 | `0c606b5ad09ae270f474471d1a4b89c16fcdbd7d10f76a9bebd898dce350061e` |
| `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_source.zip` | 29,352 | `e13507613de16f0e195d22f7f9d5228ef4a5c8cc83479d976aea97bb3bf00461` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1e9c084b84e1fc62f53bbdeca855de46a86ca14912bb98a811270e1e66d80119`) at **`2026-12-23 03:23:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_frozen.pdf.tsr` certifies `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_frozen.pdf` (SHA-256 `754b6540ec6f016fa92731485ec328d883aa088b6e8b49f7693086fac88799e0`) at **`2026-12-23 03:23:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1e9c084b84e1fc62f53bbdeca855de46a86ca14912bb98a811270e1e66d80119`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_frozen.pdf.ots` certifies `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_frozen.pdf` (SHA-256 `754b6540ec6f016fa92731485ec328d883aa088b6e8b49f7693086fac88799e0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550602
- **GitHub:** https://github.com/david44hello/paper_swcg_lebesgue_bochner_obstructions/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550602`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_swcg_lebesgue_bochner_obstructions/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_swcg_lebesgue_bochner_obstructions`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_frozen.pdf` and `Goel_SWCG_Lebesgue_Bochner_obstructions_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
