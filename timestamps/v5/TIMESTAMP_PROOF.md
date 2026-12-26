# Cryptographic Timestamp Proof — paper_weak-local-disorder-amoeba-ronkin-spectral-law (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_weak-local-disorder-amoeba-ronkin-spectral-law (v5)`
- **Proof Package Generated:** `2026-12-26 02:25:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4b1787ecff3f00573c5863b8306fd657ce6e1547b481c000ce39f6f7aeffa3e9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 02:25:22 UTC** (signed by DigiCert, serial `0xE96DEE27F73C36624E8D0A2E90D957F0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 02:25 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf` | 887,701 | `bf69b23835747ee00106acf1d391400731187ba34f5d47d34c778852b726c1b2` |
| `weak_local_disorder_amoeba_ronkin_spectral_law_v5.tex` | 110,190 | `0979505952d9ff57014abf99d5cc78b5832dc570c959108b8aef6b0f5386aebc` |
| `weak_local_disorder_amoeba_ronkin_spectral_law_v5_source.zip` | 37,817 | `8cf73c8243f9bf79fe574fcb07c53536ffe11bcb8d72df0a6186ac4174cfa12d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4b1787ecff3f00573c5863b8306fd657ce6e1547b481c000ce39f6f7aeffa3e9`) at **`2026-12-26 02:25:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf.tsr` certifies `weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf` (SHA-256 `bf69b23835747ee00106acf1d391400731187ba34f5d47d34c778852b726c1b2`) at **`2026-12-26 02:25:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4b1787ecff3f00573c5863b8306fd657ce6e1547b481c000ce39f6f7aeffa3e9`) — **Pending Bitcoin confirmation — submitted 2026-12-26 02:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf.ots` certifies `weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf` (SHA-256 `bf69b23835747ee00106acf1d391400731187ba34f5d47d34c778852b726c1b2`) — **Pending Bitcoin confirmation — submitted 2026-12-26 02:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25645242
- **GitHub:** https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25645242`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_weak-local-disorder-amoeba-ronkin-spectral-law (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf` and `weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
