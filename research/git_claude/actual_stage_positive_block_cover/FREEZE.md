# Freeze — CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`localPositivePiece T N d v := if d < N then Subtype.val '' ActualMultiportAnnularNext.cut (T.sign d v) else
ActualReembeddingContract.positiveBoundary (T.sign d v)`. This is literally the contract's definition.

`stagePositiveBlockCoverTarget` holds for every `T`, `N`; its clauses, stated together:
1. per-block preimage: for every `d`, `hd : d ≤ N` and `v`,
   `stageBlock T N d hd v ⁻¹' positiveBoundary T N = localPositivePiece T N d v`;
2. finite cover: `positiveBoundary T N = ⋃ d : Fin (N+1), ⋃ v, stageBlock T N d _ v '' localPositivePiece T N d v`;
3. each piece is `IsCompact` and `IsClosed`, and there is a `MapsTo` such that the restricted `stageBlock` into
   `positiveBoundary T N` is an `IsClosedEmbedding`.

No new premise. The raw consumer is `exactRaw`.
