# Freeze — CL-ACTUAL-C3-FULL-TRACK-CONTROL

- `source/FullTrackTarget.lean`: built by `environment/build.py` into `build/FullTrackTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `004`. Committed BEFORE any proof.
- **Stage 1.** `tailAvoidingAnnulusTarget` is the literal contract type: `∃ r, 0 < r ∧ r < collarWidth/2 ∧ ∀ z ∈ annulus r, z ∈ c.source ∧ ∀ t ζ, 1/4 ≤ t → fVal (c z) ≠ thirdCoreTrack T w t ζ`. The equality is in the ORIGINAL `BlockUnion T`, and `t = 1` is included.
- **Stage 2.** `originalC3FullTrackTarget` is my frozen `originalC3PairedCapLedgerTarget` (`132a82f2a`), copied verbatim. A `diff` against that body shows ONLY the inserted clause (6): `∀ q t ζ, q ∉ caps → 1/4 ≤ t → fVal (S q) ≠ thirdCoreTrack T w t ζ`.
- Raw consumers: `tailAvoidingAnnulusExactRaw`, `originalC3FullTrackExactRaw`.
- **Probe history.** Runs `002`/`003` contained a docstring damaged by an UNQUOTED shell heredoc (backtick names were stripped by the shell). It was repaired before the freeze; the Lean statements were unaffected. The runs are kept.
