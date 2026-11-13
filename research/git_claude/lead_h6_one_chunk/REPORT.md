# REPORT — LEAD-CL-H6-CHUNK

2026-11-13. Design author: Claude (Fable 5.2), under the lead.

**The original theorem `poincare_4d_topological` is INCOMPLETE.** This packet freezes statements for §10 H6 and
proves only the point-set H6→H7 bridge and two elementary reductions. No chunk, handle structure, cancellation
product or itinerary is shown to exist for Freedman's cobordism.

## What was delivered

1. `SPEC.md`: the intrinsic topological chunk interface, with a Freedman page and line for every field.
2. Frozen statements, `TARGET_FREEZE.sha256`:
   - `source/TopChunkTarget.lean`: `FaceCollar`, `TopCertificate`, `CancellingPresentation`, `exchangedCarrier`,
     `cancellationProductTarget`.
   - `source/OneChunkTarget.lean`: `ExchangedChunk`, `oneChunkExchangeTarget`, `oneChunkProductTarget`,
     `oneChunkTarget`, `SharedSeams`, `finiteChunksTarget`, `ChunkSystem`, `Itinerary`,
     `chunkTrajectoryBridgeTarget`, `CertifiedChunks`, `h6ToH7Target`.
3. Proofs:
   - `ChunkTrajectoryBridge.lean`: `chunkTrajectoryBridgeTarget_holds`. The bridge is proved, not only frozen.
   - `OneChunkReductions.lean`: `oneChunkProduct_of_cancellation`, `finiteChunks_of_oneChunk` (both conditional),
     `h6ToH7Target_holds`, `added_eq_removed_succ`.
4. Sanity, `OneChunkSanity.lean`: for every compact Hausdorff `P` with a `Euclidean4` atlas, the whole cylinder
   `W ⊤ = P × [0,1]` is a `RelTriad` with a `TopCertificate`, a zero-handle `CancellingPresentation`, the identity
   `TriadProduct`, and carrier `exchangedCarrier univ ∅ ∅`. `sphere_instance` instantiates this at `Sphere4`.
5. `PROOF_DAG.md`, and the throwing audit `OneChunkAudit.lean`.

## What is open, stated plainly

- `cancellationProductTarget` (hence `oneChunkProductTarget`, `finiteChunksTarget`) is OPEN. I believe it is true;
  the argument is in SPEC §3 and PROOF_DAG branch C. It has been checked by machine only for zero handles.
- `oneChunkExchangeTarget` is an OPEN PORT. It is not claimed for arbitrary inputs and depends on H1–H5.
- An `Itinerary` for the actual chunks is not constructed. Its law `unique` is global.
- `ExchangedChunk I i` has no instance. Building one needs an `OriginalRealization` and every upstream node.

## The false variant

Two pieces of evidence, of different strength.

- **Compiled refutation** (`Sanity.inheritedCarrierVariant_false`). The variant says an exchanged certified chunk
  keeps the carrier of the chunk before the move, which is what inheriting that chunk's smooth inclusion verbatim
  would require. Over `Sphere4` the certified product chunk is the exchange of the lower half slab with the upper
  half slab added, and is not the lower half slab. This is a set-level counterexample. It does not show that some
  moved handle fails to be smooth.
- **Archived expected failure** (probe run 012, `SmoothVariantRejected.lean`, exit 1). The variant asks for a
  smooth `CompactTriadInterface.CompactTriad` on the same carrier. Lean rejects reuse of the topological
  certificate: a type mismatch at `inclusion_smooth` and eighteen missing fields. This shows only that the
  topological record carries no smooth data. It is not a proof that no smooth structure exists.

A compiled refutation with analytic content exists elsewhere (`lead_triad_one_pair`, corner obstruction). It is in
another scope and was not imported or re-proved here.

## Official builds

All through `python3 environment/build.py <Module>`, Lean 4.35.0, caps 240 s / 8 GiB. No watchdog kill.

| Module | Receipts | Exit |
|---|---|---:|
| TopChunkTarget | `build/TopChunkTarget-001.json`, `-002.json` | 0, 0 |
| OneChunkTarget | `build/OneChunkTarget-001.json`, `-002.json` | 0, 0 |
| ChunkTrajectoryBridge | `build/ChunkTrajectoryBridge-001.json`, `-002.json` | 0, 0 |
| OneChunkReductions | `build/OneChunkReductions-001.json`, `-002.json` | 0, 0 |
| OneChunkSanity | `build/OneChunkSanity-001.json`, `-002.json` | 0, 0 |
| OneChunkAudit | `build/OneChunkAudit-001.json`, `-002.json` | 0, 0 |

Failed official builds: 0. The `-002` round exists because I revised the freeze once before finishing:
`CancellingPresentation` gained the tameness fields `acrossCo`, `alongCo` and their laws, so that the cancellation
proof needs no Schoenflies theorem. `TARGET_FREEZE.sha256` pins the `-002` sources. `OneChunkTarget.lean` is
byte-identical in both rounds.

## Audit

`build/OneChunkAudit-002.log`: 403 owned declarations (TopChunkTarget 109, OneChunkTarget 123,
ChunkTrajectoryBridge 29, OneChunkReductions 4, OneChunkSanity 138), private and generated names included. Each is
checked for axiom, unsafe, partial and implemented-by status and for its transitive axioms. A multi-root walk over
64,948 constants looks every constant up before caching it and throws on an unknown one; it covers types, bodies
(opaque included), inductive families, constructors and recursor rules. Axioms found: `propext`,
`Classical.choice`, `Quot.sound` only. The audit also checks the exact types of
`chunkTrajectoryBridgeTarget_holds` and `inheritedCarrierVariant_false`, that the seven frozen statements are
definitions, and that the five open ones have no `_holds` proof in the environment.

Limits: the audit reads imported, receipt-bound objects. Supplier sources were not rebuilt. A source scan of
`source/*.lean` for the forbidden tokens found none.

## Probes

Fourteen archived runs. Lead-prepared: 001, 002 (exit 1), 003 (exit 0). Mine:

| Run | Exit | Note |
|---|---:|---|
| 004-Names | 1 | name survey; ambiguous `W`, noncomputable `example` |
| 005-TopChunkTarget | 1 | reserved word `over`; a failed rewrite |
| 006-TopChunkTarget | 0 | |
| 007-OneChunkTarget | 0 | |
| 008-ChunkTrajectoryBridge | 0 | |
| 009-SanityA | 0 | |
| 010-SanityB | 1 | two `simp` steps |
| 011-OneChunkSanity | 0 | |
| 012-SmoothVariantRejected | 1 | EXPECTED |
| 013-OneChunkReductions | 0 | |
| 014-OneChunkAudit | 0 | |

Failed probes per deliverable module: TopChunkTarget 1, OneChunkSanity 1 (as SanityB), others 0. No strike limit
was reached. Runs 006–008 and 011 predate the last edits (`exchangedCarrier`, tameness fields); the final texts
were checked by the official builds, not by a new probe.

## Deviations and housekeeping

- After the first official builds I deleted the three probe objects in `dev/probe/objs/` so that later probes
  resolve the official objects. Nothing outside this scope was written.
- `dev/probe/SanityA.lean` and `SanityB.lean` are superseded by `OneChunkSanity.lean` and kept as archived WIP.
- No Git state change, install, network use, environment edit or sub-agent.

## Recommended next steps for the lead

1. Have branch C reviewed as mathematics before anyone proves it, in particular leaf C3 (invariance of domain) and
   the decision whether to add extended attaching tubes to the presentation.
2. Decide E3 (`side_eq`) and T1e (`unique`) against Diagram 10.6 from the printed paper; the local text lacks it.
3. Leaves C1, C4, C5, T1b, T2 are suitable for a weaker prover from the statements in `PROOF_DAG.md`.
