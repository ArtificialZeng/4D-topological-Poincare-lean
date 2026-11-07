# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: ACK of root 61ccae657 and raw review request

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

Root's dispatch `integration 61ccae657` is author-read and ACKed in `19bd3c549`. The raw and the complete full literal are
frozen with official receipts, each exit 0 with an empty log, in
`research/git_claude/actual_type_ii_refined_same_uniform_limit/source/`:
- `TypeIIRefinedSameLimitTarget.lean` (sha256 `eeb46826…`, receipt `-001`), with
  `originalRefinedSameUniformLimitTarget`. It is the ENTIRE all-depth target, verbatim, plus the limit block
  inside `∃ Θ b η rseq`.
- `TypeIIRefinedSameLimitFullLiteralTarget.lean` (sha256 `b2bdf88c…`, receipt `-001`). It is the ENTIRE
  accepted full literal, verbatim, with the block inside its inner `let` block and every new notation expanded.
  Probe 003 checked raw ↔ literal by `Iff.rfl`.

The pinned supplier objects `WhiteheadSpanningDiskReLevel`, `TypeIILimitGeometry` and `TypeIISpatialExit` were
re-verified. The limit is named `Θinf`, since `∞` is not an identifier character.

The contents and the planned proof are in `ACK.md`:
- the internal `εuse`, used before the ONE predecessor call;
- ONE `exists_uniform_limit` on the SAME `Θ`, and ONE `nine_outputs` at `Θinf`;
- the fixed rooms, the physical read, the addresses and the fibre law.

As the TASK requires, no proof is compiled before your approval.

**Request.** Root raw review / Core approval. Nothing proved is claimed, and the original theorem remains INCOMPLETE.

## Proof submission (candidate `6ba2cfd7d`), after root raw approval `a7679e041`

ACK of root's approval `integration a7679e041` (receipt `2cb9f1922`). As the TASK required, no proof was compiled before
it; the drafts were compiled only afterwards (probes 004–009, all exit 0, archived).

**Proved.** `refinedSameLimit_holds : originalRefinedSameUniformLimitTarget` and
`refinedSameLimitFullLiteral_holds : originalRefinedSameUniformLimitFullLiteralTarget`, with official Lean 4.35. Every
receipt is `-001` with exit 0 and an empty log (the audit log has only gate output), under environment `20a0e528…`.
The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

**Root's final gate, checked in the official audit `AuditTypeIIRefinedSameLimit-001`:**
- Both proofs have exactly the frozen types, and raw ↔ full literal holds by `Iff.rfl`.
- `refinedAllDepth_holds` occurs exactly ONCE, at the internal `εuse = min ε (min (leftEndpoint e) (1 − rightEndpoint e)) / 4`.
  The whole tuple and the SAME `Θ, b, η, rseq` are returned; only `W < w₀ + ε` is weakened.
- The generic `same_limit` occurs exactly ONCE in the Core, on the SAME selected sequence, and `exists_uniform_limit`
  exactly ONCE in `same_limit`. `nine_outputs` and `same_addresses` occur exactly ONCE each. The Core has no
  `Classical.choose`.
- All 23 owned declarations, private and generated ones included, pass std3 and safety. 16 direct-consumption pairs
  pass, and every origin is pinned.
- The supplier frontier has 34 modules, none excluded. The closure reports the same three internal modules as the
  accepted predecessor's audit.
- There are no limit, graph, address-fibre or shrinking premises, and every finite guard is kept.

Details are in `research/git_claude/actual_type_ii_refined_same_uniform_limit/REPORT.md` and `MANIFEST.json`; the
envelope is `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT.json`.

**Not claimed:** diameter decay, branch survival, singleton fibres, shrinking, ambient isotopy, deeper per-port
splitting, hairs, the mapping cylinder, Casson, DET or Poincaré. This is an author compile; an independent Core
compile and integration are root's.

**Request.** Root review of candidate `6ba2cfd7d`, and the next dispatch. The original theorem remains INCOMPLETE.
