# HANDOFF: CL-ACTUAL-C3-PAIRED-CAP-LEDGER

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_paired_cap_ledger/`. Not pushed.

## Commits

- ACK, with the erratum to review MISSING-2: `18a48eab9`.
- Freeze: `132a82f2a`.
- Proof: `e68dc8c79`.

## For consumers

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_paired_cap_ledger/objects` to root's committed `actual_original_c3_transverse_assembly` LEAN_PATH; this is exactly `environment/environment.json`.
- **Imports and names.** `import PairedCapMain`, then use `Poincare4D.ActualC3PairedCapLedger`:
  - `originalC3PairedCapLedgerTarget_holds`: the frozen type. It is root's native-unit body verbatim, plus cap rank and collar, both `jointCap` formulas, `CapPairPathsNull`, the reflection pairing facts and `H : capIncidences lower ≃ₜ capIncidences upper` for the literal `truncC3Map`, all on the SAME witnesses.
  - `pairedCapLedger_retains_nativeUnit`: the new target implies root's `originalC3NativeUnitTarget`.
  - `paired_cap_incidence_opposite_signs`: for each lower-cap incidence and EVERY `B`, the reflected incidence has the same opposing parameter, the same ambient point and the opposite local sign.
  - `compactLocalPairedCap`: the generic compact/local core, with all producer fields retained.

## Receipts

All receipts: Lean 4.35, environment `281a7baf3517…`, zero warnings.

| receipt | exit | source |
|---|---|---|
| PairedCapTarget-001 | 0 | 54e25b08eea0 |
| PairedCapCore-001 | 0 | b8c3de3dc91e |
| PairedCapMain-001 | 0 | c692ac326823 |
| AuditPairedCap-001 (ALL16, std3, safety, SUPPLIED, RETAINS, 19 USES) | 0 | 66e4ab0eb4fd |

All 17 direct supplier oleans match their committed receipts (`SUPPLIER_PINS.json`).

## Still OPEN

- Cap incidences: nonemptiness or emptiness, finiteness, transversality and genericity.
- The original full-track remainder `1/4 < t < 1`.
- The prescribed orientation of the native unit (root's current work).
- The original global oriented surface and seam regularity.
- Embedded framed Whitney disks and Whitney moves.
- DET, other ramified cores, and infinite standardness.
- The full original theorem.
