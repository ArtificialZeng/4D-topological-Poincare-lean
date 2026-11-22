# R16 H6–H7 seam status

Paths below are relative to /Users/zeng/Lean4D-worktrees. H6 means
`claude-q/research/git_claude/lead_h6_one_chunk`. Migration means
`codex-3/research/git_codex/lead_h456_migration`. Read the current gates over the older H6 open-status snapshot.
All statements use the one realization fixed by the entry to H1. The first pair in Diagram 10.6 is 0 → 1.
Trajectory direction comes from the actual face owners.

| Frozen statement / producer | Source | Status |
|---|---|---|
| `ExchangedChunk I i`, `oneChunkExchangeTarget I i = Nonempty (ExchangedChunk I i)` | H6 `source/OneChunkTarget.lean:160,180` | OPEN. The witness fixes the actual exchanged carrier, inherited side and side chart, a TOP certificate, and the cancelling presentation with its indexed sphere and crossing equations. |
| `H456.LegacyH6.ActionR4.added_eq_successor`, `H456.PortH6.ActionR4.added_eq_successor`, `Gate.live_added_successor` | Migration `source/H456H6.lean:96,332`, `source/H456Gate.lean:107` | PROVED. The added set is the union of the time-one images of canonical successor traces. In H6's legacy type it is definitionally `I.removed (i+1)` by `added_eq_removed_succ` (H6 `source/OneChunkReductions.lean:23`). No face label follows from this equation. |
| `Gate.live_h45_to_h6`, `ExchangedChunkR4.toOld` | Migration `source/H456Gate.lean:92`, `source/H456H6.lean:126` | CONDITIONAL. They take supplied Whitney-formula or certified exchange data. The latter preserves the original triad and its faces. |
| `cancellationProductTarget`, `oneChunkProductTarget I i` | H6 `source/TopChunkTarget.lean:145`, `source/OneChunkTarget.lean:187`, `source/OneChunkReductions.lean:27` | PROVED at the stated quantifiers. `cancellationProductTarget_holds` (codex `research/git_codex/lead_h6_cancellation/source/H6CModelFinish.lean:404`, gate `AcceptH6CancellationFull`) gives the product for every supplied certified cancelling exchange. |
| `oneChunkTarget I i` | H6 `source/OneChunkTarget.lean:191` | OPEN. It still needs an exchanged chunk. |
| `FaceIncidence A B`, `SharedSeams Z` | H6 `source/OneChunkTarget.lean:28,41` | OPEN on the actual chunks. The intersection of carriers is contained in the union of upper/lower, lower/upper and side/side intersections. `SharedSeams.sides` also asks for equality of the prescribed ambient side coordinates. |
| `finiteChunksTarget I` via `finiteChunks_of_oneChunk` | H6 `source/OneChunkTarget.lean:197`, `source/OneChunkReductions.lean:33` | CONDITIONAL on the certified finite family and `SharedSeams`. Its mark agreement is the local product's ambient lower coordinate and unnormalized time on the sides. |
| `CertifiedChunks I` and its projections `system`, `toCancelledChunksR3` | H6 `source/OneChunkTarget.lean:206,213,222` | OPEN to inhabit. The product is supplied by cancellation once each chunk is certified. Ambient cover and local finiteness of the exchanged carriers remain open. The projections are PROVED definitions on supplied data. |
| `Itinerary Cc.system` and `Itinerary.continuation` | H6 `source/OneChunkTarget.lean:82,96` | OPEN to construct. It stores continuous `base/start/stop`, strict windows, bottom rooting, at most two legs, bottom cover and both successor/predecessor reachability, continuation, overlap incidence, side mark agreement and global mark uniqueness. |
| `chunkTrajectoryBridgeTarget_holds`, `h6ToH7Target_holds` | H6 `source/ChunkTrajectoryBridge.lean:199`, `source/OneChunkReductions.lean:42`, target H6 `source/OneChunkTarget.lean:232` | CONDITIONAL as suppliers of H7. The proofs compile at their frozen types. The latter takes `Cc : CertifiedChunks I` and `L : Itinerary Cc.system` and returns H7 for the same R. Gate `AcceptH6OneChunk`. |
| `Section10SkeletonR3.H7TargetR3 R`, `H2R5Port.H7TargetR3 R` | codex-4 `research/git_codex/lead_section10_skeleton/source/Section10SkeletonTargetR3.lean:72`; claude-q `research/git_claude/lead_h2_export_r5/source/H2R5PortTarget.lean:74` | OPEN. Both use `H7Target R = Nonempty (CompactBlockCharts (W U) (P × unitInterval))`. |

## Exact read at the first seam

For `S := Cc.system`, use `i := 0`, `j := 1`, and the **same** `x : W U` with
`hi : x ∈ (S.Z i).upper` and `hj : x ∈ (S.Z j).lower`. The two lower-face reads are
`y := ((S.product i).e ⟨x,(S.Z i).upper_in hi⟩).1` and `z := ⟨x,hj⟩`.
`TriadProduct.upper` forces the first product time to 1 and `TriadProduct.lower`
forces the second product pair to `(z,0)`. The exact required fields are
`base j z = base i y` and `start j z = stop i y`.
Equivalently the existing normalized carrier marks agree, by `Itinerary.mark_upper` and
`Itinerary.mark_lower`. No equality between `y.val` and `z.val` is used.
The field quantifies over every such x, including points also on a side if both face memberships hold.
Plugging it into `mark_overlap` additionally requires `faces` to find a branch
and `side_agree` in the side branch (H6 `source/ChunkTrajectoryBridge.lean:59–68`).
`forward` and `backward` must find the respective face owners before applying it (lines 95–99,142–143).

The live H456 gate uses `BlueprintCore` and the parallel frozen
`H2R5PortH6` declarations in claude-q `research/git_claude/lead_h2_export_r5`.
`source/H2R5PortOneChunk.lean:31,85,99,209,235` repeats the same incidence,
continuation and certified-chunks clauses on that type. Its continuation and
certified packages remain OPEN. `H2R5PortH6.h6ToH7Target_holds`
(`source/H2R5PortReductions.lean:45`) is CONDITIONAL.
`H456.PortH6.CertifiedChunksR4.system` is the proved projection through the
R5-port `toOld` (Migration `source/H456H6.lean:467–480`).

## Diagram 10.6 handoff

H6 `HANDOFF.md:35–36` and `SPEC.md:112–114,159–163` flag `ExchangedChunk.side_eq`
and `Itinerary.unique`. H6 `PROOF_DAG.md:65,73,80–84` also lists actual face incidence,
continuation, reachability and side identification as open. The printed diagram is present in the
local Freedman PDF on printed page 444 (PDF page 88). The OCR omits its drawing.
The picture places the initial z₀ below z₁ and the next X₂ below X₁, with shaded slab products.
Use p.444 Specs 0–2 for incidence and side products, and p.451 for the post-exchange
two-chunk assertion. The shaded slabs and corner labels must be read on the actual post-exchange
carriers. The face and side owners remain open on the legacy `Blueprint` and
accepted successor-trace data.
