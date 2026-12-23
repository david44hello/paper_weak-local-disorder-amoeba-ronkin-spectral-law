# Cryptographic Timestamp Proof — paper_weak-local-disorder-amoeba-ronkin-spectral-law (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_weak-local-disorder-amoeba-ronkin-spectral-law (v4)`
- **Proof Package Generated:** `2026-12-23 03:19:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8fd75e3fbab2efececf2f3ec41e241ccbfb2bfff77d7dbfc14a0e8ab5616094d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:19:45 UTC** (signed by DigiCert, serial `0xC302742E7C69A445342B6E9FB71A03A3`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:19 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `weak_local_disorder_amoeba_ronkin_spectral_law_v4_frozen.pdf` | 921,632 | `e1f71990884a8479f58f2b976579bbded651d2f1a31a53d56898fcf938c2b40c` |
| `weak_local_disorder_amoeba_ronkin_spectral_law_v4.tex` | 110,477 | `34685e8648eadaa9362b73a6364f55858a31527cdbb8edd63f159684b804ee28` |
| `weak_local_disorder_amoeba_ronkin_spectral_law_v4_source.zip` | 38,023 | `41fd55888e9434cf790639bc66fedbb1aa5032685fd41d13e239bd41b7ca60b3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8fd75e3fbab2efececf2f3ec41e241ccbfb2bfff77d7dbfc14a0e8ab5616094d`) at **`2026-12-23 03:19:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `weak_local_disorder_amoeba_ronkin_spectral_law_v4_frozen.pdf.tsr` certifies `weak_local_disorder_amoeba_ronkin_spectral_law_v4_frozen.pdf` (SHA-256 `e1f71990884a8479f58f2b976579bbded651d2f1a31a53d56898fcf938c2b40c`) at **`2026-12-23 03:19:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8fd75e3fbab2efececf2f3ec41e241ccbfb2bfff77d7dbfc14a0e8ab5616094d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `weak_local_disorder_amoeba_ronkin_spectral_law_v4_frozen.pdf.ots` certifies `weak_local_disorder_amoeba_ronkin_spectral_law_v4_frozen.pdf` (SHA-256 `e1f71990884a8479f58f2b976579bbded651d2f1a31a53d56898fcf938c2b40c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550555
- **GitHub:** https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550555`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `weak_local_disorder_amoeba_ronkin_spectral_law_v4_frozen.pdf` and `weak_local_disorder_amoeba_ronkin_spectral_law_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
