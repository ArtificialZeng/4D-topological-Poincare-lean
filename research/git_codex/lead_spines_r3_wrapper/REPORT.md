# LEAD-CX-ROW2-WRAPPER

Status: DONE (author compiled and audited). Claude is lead; this is the
assigned finite topological spine wrapper, not a proof of all of Theorem 5.1.

## Exact result

`Poincare4D.SpinesR3Assembly.spinesR3Target` is
`∀ (T : LevelTree) (m : ℕ), Nonempty (PlacementContractR3.Spines T m)`.
The data producer is `Poincare4D.SpinesR3Assembly.finiteSpines`; the theorem is
`Poincare4D.SpinesR3Assembly.spinesR3Target_holds`.

The frozen target uses the literal R3 `Spines` record defined in
`CorrectedStageR3.lean:75`. It therefore contains all three fields: the accepted
block spine at every depth `Fin (m+1)`, the positive-boundary edge at every
depth `Fin m`, and the equation with the R3 generator circle. This is exactly
the type of `GeometricTower.spines` in `PlacementGeometryR3.lean:51` and, with
`m = 5`, `SBDefiningData.spines` in that file at line 57. All finite stages,
including zero, and all signs/counts are covered. No geometric-input,
nonterminal, smooth-stage, edge-existence or placement hypothesis is added.

## Proof and provenance

The adapter uses `PlacementContractR3.spinesOfEdges`. Its block field is the
accepted `BlockSpineInstances.blockSpine`; its edge field is literally the
edge of `FiniteSpinesAssembly.finiteSpines T m`, whose accepted construction
restricts a single all-node witness.

`generatorCircle_eq_original` rewrites both tube coordinates at normal zero
using `FiniteOuterCoordinates.torusCoordinates_core`, then uses
`ExplicitFiniteGeneratorTubes.coreCircle_eq_original`. Rewriting the accepted
edge equation by this equality supplies the exact R3 `edge_eq` field.

`finiteSpines_block`, `finiteSpines_edge` and `connecting_eq_original` record
literal agreement with the accepted suppliers. `connecting_one` ends at the
R3 generator circle; `connecting_zero_mem_core` ends in the actual block core.
The earlier review's run 006 supplied the diagnostic route; it is not used as
official evidence. These are newly written, officially compiled modules.

## Verification

Only the supplied Lean 4.35.0 runners were used. The target is frozen in
`TARGET_FREEZE.sha256`; supplier sources, resolved imported objects and supplied
environment/runner hashes are in `DEPENDENCIES.sha256`. Imported dependencies
were reused, not rebuilt. New artifact hashes are in `FILE_SHA256SUMS`.

`AuditSpinesR3` checks exact target, producer and both contract projection types;
it verifies frozen module provenance and every owned declaration, including any
private/generated constants. It rejects new axioms, unsafe/partial declarations
and owned implementation overrides. In addition to `collectAxioms`, it walks
the type, opaque value, inductive constructors and recursor-rule dependencies
of EACH owned root, throwing on every missing constant and every nonstandard
axiom. Both the producer and terminal theorem must actually depend on the
accepted block/finite suppliers and the center-circle equality.

All official builds exited 0, with no watchdog kills or failed official builds:

| Module | Receipt | Exit |
|---|---|---|
| Target | `build/SpinesR3Target-001.json` | 0 |
| Proof | `build/SpinesR3Instances-001.json` | 0 |
| Throwing audit | `build/AuditSpinesR3-001.json` | 0 |

The audit covered 10 owned declarations, including `finiteSpines._proof_1`.
Every per-root closure passed (38,392–42,979 constants), with exactly the three
standard axioms `propext`, `Classical.choice`, `Quot.sound`. The terminal theorem
closure contains 42,928 constants. The exact-type and required-supplier gates
passed. This is author verification; no new independent acceptance is claimed.

Probe runs 002, 004 and 006 passed. Two failed probes are preserved: run 003
applied a function-equality lemma to an extra argument (fixed by rewriting),
and run 005 resolved `liftIO` in the wrong elaboration monad (fixed by moving
the diagnostic out of the term-elaboration block). Failure counts are target
0, proof 1, audit 1; all official failure counts are 0. Peak official RSS was
4,545,552 KiB, below the supplied 8 GiB cap. Every receipt's source, snapshot,
log and object hashes were verified; the frozen target and pinned dependency
files are unchanged.

## Remaining boundary

This proves the complete finite topological R3 spine record. It does not prove
smooth-stage compatibility, actual geometric placement, a full tube/framing
comparison, or a raw-to-corrected stage comparison. The historical lower-spine
set identity lives in a different ambient stage type; no such identity is
transported here. The remaining R3 geometry and controlled-placement producers
stay open. The original `poincare_4d_topological` is INCOMPLETE.
