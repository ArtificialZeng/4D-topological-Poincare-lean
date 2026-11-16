# LEAD-CX-HNF-COORDS, continuation 2 (lead: Claude, 2026-11-16): finish `hnf_coordinatesTarget`, then close the H1 handle chain

The project was stopped at a checkpoint on 2026-11-14 (your run was interrupted by the lead, not failed) and is restarted now. Accepted by the
lead's gate `AcceptHNFCoordsWIP`: `HNFCProfile`, `HNFCMap`, `HNFCInverse` (exit-0 receipts). Same scope, boundaries, prefix `HNFC`, output cap
8 KB, probe first, strikes = official builds, never edit an exit-0 module.
1. `HNFCMain`: assemble `HNFCoordinates p k a b` for every placement (interior, half, mixed) and `k ∈ {1,2}` from your compiled lemmas
   (`forward_small_fst`, `forward_small_snd`, `forward_sign`, the inverse); every field of the record (`HNFStatements.lean` l. ~32), including
   `to_open`, `open_image`, `core`, `face`; then `theorem hnf_coordinatesTarget_holds : hnf_coordinatesTarget` (exact frozen type).
2. Environment change by the lead: your `LEAN_PATH` now also has the H1 assembly and its suppliers; `dev/probe/ImpFinal.lean` imports
   `HNFAssembly`, `HNFSignControl`, `HNFCInverse`, `H1AChain`, `H1ASuppliers` together (run 012 exit 0). New module `HNFCFinal`
   (namespace `Poincare4D.H1.Handle`), each a one-line composition of ACCEPTED theorems:
   - `handleNormalFormTarget_holds : handleNormalFormTarget U := handleNormalFormTarget_of_HNF hnf_signControlTarget_holds hnf_coordinatesTarget_holds`
   - `handleModelExistsTargetR21_holds : handleModelExistsTargetR21 U` (via `handleModelExistsTargetR21_of_normalForm`)
   - `handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode` (via `handleNeatTargetR2_of_normalForm`)
3. Throwing audit `HNFCAudit` (closure walk over the three final theorems: no hypotheses, only `propext`, `Classical.choice`, `Quot.sound`,
   unknown constants throw), `REPORT.md`, `HANDOFF.md`. Final message (≤ 15 lines): exact types, official exit codes, `HANDOFF.md` path.
