# HANDOFF: CL-ACTUAL-C3-FULL-TRACK-CONTROL

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_full_track_control/`. Not pushed.

## Commits

- ACK: `3e81ad6bb`.
- Freeze: `35ae13712`.
- Proof: `342c0b82e`.

## For consumers

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_full_track_control/objects` to the `actual_c3_paired_cap_ledger` LEAN_PATH (its objects, then root's assembly path); this is exactly `environment/environment.json`.
- **Imports and names.** `import FullTrackMain`, then use `Poincare4D.ActualC3FullTrackControl`:
  - `tailAvoidingAnnulusTarget_holds`, the literal Stage 1 type. There is `r ∈ (0, collarWidth/2)`. On the `r`-annulus the marked chart lies in its source and avoids `thirdCoreTrack T w t ζ` for all `t ≥ 1/4`, `t = 1` included, in the ORIGINAL `BlockUnion T`.
  - `originalC3FullTrackTarget_holds`: the paired cap ledger verbatim plus clause (6), non-cap full-tail avoidance, all on the SAME `χ, d, ε, a, b, θ, ell, S, p`. The sphere radius is chosen AFTER `r` (`min ρ r`).
  - `fullTrack_retains_pairedCapLedger`: the new target implies `originalC3PairedCapLedgerTarget`.
  - `compactLocalFullTrack`: the generic core, which also exports `two_lift_chart_or_cap` for every `R > ε`.
  - `trackTail_image_closed`: the closed compact tail image in `BlockUnion T`.

## Receipts

All receipts: Lean 4.35, zero warnings.

| receipt | exit | source |
|---|---|---|
| FullTrackTarget-001 | 0 | c17fb89970cb |
| TailAnnulus-001 | 0 | 936dc758c211 |
| FullTrackCore-001 | 0 | 4e0ad8246cec |
| FullTrackMain-001 | 0 | f22fbeaa7302 |
| AuditFullTrack-001 (ALL22, std3, safety, SUPPLIED ×4, RETAINS, 19 USES) | 0 | 9df2d7f33370 |

- All 18 direct supplier oleans match their committed receipts (`SUPPLIER_PINS.json`).
- **Ambient input.** No input was missing. `T2Space (BlockUnion T)` is the existing `instT2SpaceBlockUnion_torusCollar` (`TorusCollar.lean:137`, std3). Continuity is my `continuous_thirdCoreTrack` together with `fVal = val ∘ val`.

## Still OPEN

- Cap-region control against the tail or the truncated source (pairing only, no finiteness or transversality).
- Other children's cores, the parent core and other ramified pieces.
- The global oriented surface and smooth seam.
- The prescribed orientation of the unit (root).
- Generic finite intersections, framing, embedded Whitney disks, Whitney moves and DET.
- The full original theorem.
