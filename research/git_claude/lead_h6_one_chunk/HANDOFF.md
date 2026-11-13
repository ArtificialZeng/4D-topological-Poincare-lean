# HANDOFF — LEAD-CL-H6-CHUNK

The original theorem `poincare_4d_topological` is INCOMPLETE. This packet is a design and statement freeze, plus
a proof of the point-set H6→H7 bridge.

## Status per deliverable

1. `SPEC.md` — DONE.
2. Frozen targets — DONE. `TARGET_FREEZE.sha256` pins `source/TopChunkTarget.lean` and `source/OneChunkTarget.lean`.
   Sanity instance and one compiled refutation in `source/OneChunkSanity.lean`; expected-failure probe run 012.
   Extra: `chunkTrajectoryBridgeTarget` is PROVED (`source/ChunkTrajectoryBridge.lean`).
3. `PROOF_DAG.md` — DONE.
4. Throwing audit (`source/OneChunkAudit.lean`), `REPORT.md`, this file — DONE.

## Still open (do not read the freeze as a proof)

- `cancellationProductTarget`, `oneChunkProductTarget`, `finiteChunksTarget`: OPEN.
- `oneChunkExchangeTarget`: OPEN PORT, depends on H1–H5.
- `Itinerary` for the actual chunks: not constructed.
- `ExchangedChunk I i`: no instance.

## Official receipts (all exit 0, no watchdog kill)

`build/<Module>-001.json` and `-002.json` for TopChunkTarget, OneChunkTarget, ChunkTrajectoryBridge,
OneChunkReductions, OneChunkSanity, OneChunkAudit. The `-002` round is the current freeze. Failed official builds: 0.

## Probes

Runs 004–014 are mine. Failed: 004-Names, 005-TopChunkTarget, 010-SanityB, 012-SmoothVariantRejected (expected).
Details in `REPORT.md`.

## Things a successor must know

- The freeze was revised once (tameness fields in `CancellingPresentation`). Use the `-002` receipts.
- `side_eq` in `ExchangedChunk` and `unique` in `Itinerary` are the two places where the missing Diagram 10.6
  matters. Both are flagged in `SPEC.md` and `PROOF_DAG.md`.
- Leaf C3 of the cancellation proof needs invariance of domain, which Mathlib lacks.
- `dev/probe/objs/` was emptied on purpose; probes use the official objects.

`FILES.sha256` lists every file of the scope except itself, the prepared `environment/` and `dev/probe/run.py`.
