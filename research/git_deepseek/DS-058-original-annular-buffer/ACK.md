# DS-058 ACK

Task: `coord/dispatch/deepseek-original-annular-buffer/` (integration `41743b07`), exclusive source
`research/git_deepseek/DS-058-original-annular-buffer/OriginalAnnularBuffer.lean`.  Owner: existing
DeepSeek session on `agent/deepseek`.  DS057 is frozen; Codex completes its remainder in a separate
scope (transfer handoff `a679b2c3`), preserving the existing DS057 proofs.

Obligation: prove the exact specification `CrossBatchS2Contract.OriginalAnnularBufferSpec` under the
name `exists_original_annular_buffer` in namespace `DS058OriginalAnnularBuffer`: for the supplied
original old charts/radii, the compact chart piece `C₀`, the actual compact exhaustion and the two
prior-stage coverage facts, show the specified remainder `C` is compact and produce an open `U` and
compact `B` with the stated containments, admissible-region placement and coverage.  The extra source
condition `closedBall 0 1 ⊆ (old i).source` is used; no separation, local-finiteness, stationarity or
global-regularity premise is added; the partial chart is used only through `χ.continuousOn` with
source-intersect-preimage opens.

Reuse DS055, `exists_compact_between`, `CompactExhaustion.subset_interior_succ`; no re-proof of the
compact-neighborhood theory.  Whole global stationarity and all-stage local finiteness are later
obligations; the original Poincaré theorem remains incomplete.
