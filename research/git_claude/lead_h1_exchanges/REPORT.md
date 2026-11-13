# REPORT — LEAD-CL-H1-DESIGN

2026-11-13. Design and statement freeze for §10 H1. The original theorem is INCOMPLETE. H1 is NOT proved: five
improvement statements and one frontier identity are open.

## Result

`H1Target R := Nonempty (H1Output R)` is frozen for the same `R : OriginalRealization U`. `H1Output R` contains the
`ImprovedEndsR2 R` that H2 and H6 already consume, band provenance from the levels of `R`, and regular defining
functions for the tails. It is reduced, by proved Lean, to six open leaves:

- `improveTarget R k` for k = 0,…,4 (one per improvement, each a local modification of a protected stage);
- `neatLevelTarget U` (the frontier of a regular superlevel set is the whole level).

## Official builds (all exit 0, no warnings)

| Module | Receipt | Content |
|---|---|---|
| `H1Target` | `build/H1Target-001.json` | FROZEN definitions and targets |
| `H1Band` | `build/H1Band-001.json` | six `ImprovedEnds` fields from band provenance |
| `H1Thinning` | `build/H1Thinning-001.json` | protected reindexing `thin` |
| `H1Stage0` | `build/H1Stage0-001.json` | stage 0 for every `R` |
| `H1Assembly` | `build/H1Assembly-001.json` | sub-targets ⇒ `H1Target`; port to `H1TargetR3`; consumer lemmas |
| `H1Sanity` | `build/H1Sanity-001.json` | instance, three rejected variants |
| `H1NeatPiece` | `build/H1NeatPiece-001.json` | `neatPieceTarget` from `neatLevelTarget` |
| `H1Audit` | `build/H1Audit-001.json` (six modules), `build/H1Audit-002.json` (seven modules, current) | throwing audit |

No official build failed. Probe failures: H1Audit 2 (an identifier name; then the audit itself rejecting a
compiler-generated `_unsafe_rec` constant, see below), H1NeatPiece 2. Probe runs are in `dev/probe/runs`.

Audit `H1Audit-002`: `EXACT_TYPES PASS` (7 statements), `FROZEN_DEFINITIONS_AND_OPEN_STATUS PASS`,
`ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS`; 257 owned roots, closure of 65124 constants, axioms `propext`,
`Classical.choice`, `Quot.sound` only.

## What was checked and how

- Sanity instance: `Sanity.stage0_instance` — for every `R`, a protected stage whose tail n is the original tail
  3n+1. The library has no realization without critical points, so this is the honest trivial case: it has no
  invariant. `Sanity.idImprovement` shows `LocalImprovement` is inhabited without any exchange.
- Rejected false variants: `trivialEndsVariant_false` (all tails `univ`), `constantProvenanceVariant_false`
  (a constant nonempty tail system has no band provenance), `trivialOutputVariant_false`.
- `h1TargetR3_schema_refutable` compiles gap G1: the R3 target has no fixed meaning.
- `h1Target_iff`: the output record is exactly "a stage with five invariants and frontier charts"; it asks nothing
  the sub-targets do not deliver.

## Things the lead should know

1. **The exchange itself is not formalized.** Protection is recorded as a consequence (disjoint bands, cumulative
   invariants), not as a list of handles. I drafted a handle-move relation and did not freeze it, because I could
   not settle from the text how a subtracted 2-handle of improvement 4 meets V'. See SPEC §5. The common sub-leaf
   "one handle keeps a `NeatFrontier`" is DESIGN-OPEN and blocks I2–I5.
2. **I have not proved that the open leaves are true.** I checked each `improveTarget R k` against Freedman's
   argument by reading, including two points where my first draft was false or doubtful: the improvement must be
   allowed on a subsequence (`sel`), since the first tail has no predecessor to contain its exchanges; and parity
   must survive every reindexing. Both are in the frozen statement. A hidden false case would most likely be an
   unusual stage `T` permitted by `ProtectedTails` but never produced by the construction.
3. **The audit caught one thing.** The first `idx` was defined by structural recursion; Lean generated
   `idx._unsafe_rec` and the audit threw. `idx` is now an explicit `Nat.rec`. The audit was not weakened.
4. `RemainingGeometryR3.protected_exchanges` is still a free field. To close G1 the skeleton owner must set it to
   `H1.protectedExchanges R` (or accept `h1TargetR3_of_h1Target` with that hypothesis).
5. `ImprovedEnds.frontier_smooth` stays as weak as before; the new strength is in `H1Output.neat`.
6. Existing material listed in PROOF_DAG.md for I1 and I2 was located by name and statement only. I did not check
   that the earlier π0 construction's tails carry a `NeatFrontier`.

## Files

`SPEC.md`, `PROOF_DAG.md`, `REPORT.md`, `HANDOFF.md`, `source/H1*.lean` (8 modules, 9 receipts in `build/`),
`TARGET_FREEZE.sha256` (frozen module), `FILES.sha256`.
