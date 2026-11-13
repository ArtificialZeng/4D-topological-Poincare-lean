# HANDOFF — LEAD-CL-H1-DESIGN (Claude, design author)

Status 2026-11-13: ALL FOUR DELIVERABLES DONE. H1 itself is NOT proved (six open leaves). Original theorem INCOMPLETE.

| # | Deliverable | Status |
|---|---|---|
| 1 | `SPEC.md` | done |
| 2 | `source/H1Target.lean` frozen (`TARGET_FREEZE.sha256`); sanity `source/H1Sanity.lean` | done, official exit 0 |
| 3 | Assembly reduction proved (`H1Band`, `H1Thinning`, `H1Stage0`, `H1Assembly`, `H1NeatPiece`); `PROOF_DAG.md` | done, official exit 0 |
| 4 | `source/H1Audit.lean` (throwing), `REPORT.md`, this file | done, official exit 0 |

## Official receipts (all exit 0, logs have no warnings, sources match receipts)

H1Target-001, H1Band-001, H1Thinning-001, H1Stage0-001, H1Assembly-001, H1Sanity-001, H1NeatPiece-001,
H1Audit-001 (six owned modules), H1Audit-002 (seven owned modules; the current audit). No failed official build.

## The frozen statement

`Poincare4D.H1.H1Target R := Nonempty (H1Output R)`, with
`H1Output R = { ends : ImprovedEndsR2 R, provenance : BandProvenance R ends.raw.tail, neat : ∀ n>0, NeatFrontier U (ends.raw.tail n) }`.

Proved: `h1Target_of_leaves : (∀ k < 5, improveTarget R k) → neatLevelTarget U → H1Target R`.

## Open leaves (see PROOF_DAG.md)

- `improveTarget R 0..4` — improvements 1..5. I1 is assignable now (M–L). I2–I5 are blocked by one DESIGN-OPEN
  sub-leaf: "one embedded handle added to / removed from a set with a `NeatFrontier` keeps a `NeatFrontier`".
- `neatLevelTarget U` — assignable now (M), no Freedman content.

## Open decisions for the lead

1. Set `RemainingGeometryR3.protected_exchanges := H1.protectedExchanges R` in the skeleton (I cannot edit it).
2. Design the handle sub-leaf together with H2 (SPEC §5: the incidence of improvement-4 handles with V' is unsettled).
3. The truth of `improveTarget R k` was checked by reading Freedman only; see REPORT "Things the lead should know" 2.

## If a successor continues

- Do not edit `source/H1Target.lean` (frozen; hash in `TARGET_FREEZE.sha256`). Extensions go in new `H1*` modules
  and must be added to `ownedModules` in `H1Audit.lean`.
- Probe first: copy the source to `dev/probe/` and run `python3 dev/probe/run.py dev/probe/X.lean X.olean`.
- Do not define functions by structural recursion in owned modules: the audit rejects the generated `_unsafe_rec`.
  Use `Nat.rec` (see `LocalImprovement.idx`).
