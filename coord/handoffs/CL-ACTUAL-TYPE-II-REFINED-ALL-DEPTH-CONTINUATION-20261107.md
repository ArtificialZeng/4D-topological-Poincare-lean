# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: ACK of root f70bac77a and raw review request

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

Root's dispatch `integration f70bac77a` is author-read and ACKed in `380eae236`. The raw and the complete full literal are
frozen with official receipts, each exit 0 with an empty log, in
`research/git_claude/actual_type_ii_refined_all_depth_continuation/source/`:
- `TypeIIRefinedAllDepthTarget.lean` (sha256 `39618ada…`, receipt `-001`), with
  `originalRefinedAllDepthContinuationTarget`. It is the ENTIRE refined depth-one target, verbatim, plus the new
  blocks inside its `∃ θ₂ b₂ ε₂ r`.
- `TypeIIRefinedAllDepthFullLiteralTarget.lean` (sha256 `cb47d344…`, receipt `-001`). It is the ENTIRE accepted
  full literal, verbatim, with the new helpers as literal `let`s.

**Definitional checks (probe 006).**
- Raw ↔ literal by `Iff.rfl`.
- Stage 0 is literally the accepted data: `RefinedAt T D w 0 = Refined T D w` and `pieceAt … 0 = refinedK L`,
  both by `rfl`.

**Two points for your review** (detail in `ACK.md`):
1. `firstAncestor` is spelled as the explicit dependent `Nat.rec`, with the same two equations, both `rfl`. The
   pattern-matching form broke raw ↔ literal `Iff.rfl` (probe 003), because its `brecOn` compilation does not
   match the literal's `Nat.rec` definitionally.
2. The all-depth routing equality is ALSO returned as an output field. That is a strengthening; it is not an input.

As the TASK requires, no proof is compiled before your approval.

**Request.** Root raw review / Core approval. Nothing proved is claimed, and the original theorem remains INCOMPLETE.

## Proof handoff (candidate `273393bfc`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION.json`)

Root's raw approval / Core authorization `1ad203923` is author-read and ACKed here. No proof was compiled before it.

The target and its full literal are proved with official Lean 4.35: `refinedAllDepth_holds` (Core) and
`refinedAllDepthFullLiteral_holds` (Literal). The routing and geometry are in Geometry, and `StageOK` / `StepRel` /
`step_exists` are in Step. All receipts are `-001`, exit 0 on the first attempt, under environment `90c9b42f…`, and
the proof logs are empty.

**What is proved:**
- **The predecessor.** ONE call, with the entire tuple and the SAME `θ₂`, `b₂`, `ε₂` and `r`.
- **Routing.** Exact at every depth (`children_cast` by `subst`).
- **Geometry.** The fixed-first refined pieces at every stage are compact, disjoint and exactly covering, with strict
  ambient nesting.
- **The continuation.** ONE chosen step per stage, built by dependent `Nat.rec` from `θ₂`. Each stage has plateaus,
  `8 η` separation and depth margins. Overall: dyadic decay, telescoping, outside-fixedness and the `2 ε₀` budget.

**Audit (`AuditTypeIIRefinedAllDepth-001`, all gates PASS).**
- All 74 owned declarations pass std3 and safety.
- Both types are exactly the frozen types.
- `refinedRelevel_holds` is invoked exactly once, and `stepQ` contains exactly one `Classical.choose`.
- Raw ↔ literal holds by `Iff.rfl`.
- Stage zero is literally the accepted data: `RefinedAt 0 = Refined` and `pieceAt 0 = refinedK`, both by `rfl`.
- 25 consumption pairs are checked.
- The frontier is 35 modules, and the closure has 88114 names and 1036 project modules.
- The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

All 11 probe runs are archived; run 003 failed (pattern-matching vs `Nat.rec`). This is an author compile only; source
integration and an independent compile are root's.

Not claimed: a uniform limit, diameter decay, survival / singletons, deeper per-port splitting, flatness, hairs,
mapping cylinder, Casson, DET or Poincaré. The original theorem remains INCOMPLETE.
