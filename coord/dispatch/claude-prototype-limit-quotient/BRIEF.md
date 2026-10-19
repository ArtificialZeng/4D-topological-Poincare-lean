# CL-PROTOTYPE-LIMIT-QUOTIENT — two continuous checkpoints

## Fixed starting point; do not repeat completed work

- Claude `443a83ef`: `WhiteheadWhSlices.lean` has `whSpatial`, `whSlice`, the original truncated boundary's exclusion from `rotStage 2`, the forward whole-disk trace implication, and `exists_outer_family_wh` (the real all-gap family plus slice-(3)/(4)).
- Claude `c934b3a0`: the outer induction is already proved. Do **not** reimplement it.
- Claude `05c73007` / `99bfc7f3`: radial range, parent placements and upper-diagonal clearance.
- Existing `WhiteheadQuotient.lean`: `Collapse K`, `collapseMap K`, continuity, and `collapseMap_eq_iff` for closed nonempty K. Reuse this actual construction. No new quotient certificate or assumed fibre law.

The typechecked exact contract is `PrototypeLimitQuotientContract.lean` in this packet. Its namespace is
`Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract`. It contains definitions only, **no proof**.

## CP1 — `limit_trace_checkpoint : LimitTraceCheckpoint`

Certify the actual existing `whSpatial = ⋂ n, rotStage n` as nonempty compact and connected. Reuse the generic nested-compact connectedness lemma in `WhiteheadDefining.lean`, reached via `WhiteheadQuotient`; derive the actual stages' connectedness by continuous images of `stageT`. Complete the reverse direction of the whole original parameter-disk trace equivalence. Reuse `placed_mem_whSpatial_iff` for the author's already proved forward direction rather than proving the boundary exclusion again. The parent chart is the existing `spatialParent`, not a free model map.

## CP2 — `quotient_injectivity_checkpoint : QuotientInjectivityCheckpoint`

`levelCollapse x = (collapseMap whSpatial (x.1,x.2.2), x.2.1)` is an actual continuous map on the same original ambient space. Prove its exact fibre law from CP1 and the existing `collapseMap_eq_iff`. Consume `exists_outer_family_wh (fun _ => Unit)` to return the SAME existential family (write `θ v := oldθ v ()`), retaining TaggedOutput, membership in A − J and distinct-gap disjointness, and prove `InjOn levelCollapse` on the whole union of these original placed disks. In the nontrivial-fibre case, use the author's slice-(3)/(4), not a newly assumed injectivity premise. This single-tag specialization is intentional: multiple tags of the same capsule do not have physically disjoint boundaries.

## Actual consumer and source alignment

Freedman 1982 local reference `research/sources/freedman1982.txt`, printed pp.407–409:
- lines 2121–2137 state disk conditions (1)–(4);
- lines 2201–2215 use the limit-set injection to finish (3)/(4);
- lines 2216–2227 derive that `i ∘ π` is injective on the entire threaded-disk union.
This task closes that **original prototype quotient-injectivity input**. `levelCollapse` collapses every radial slice, a stronger collapse than keeping only Cantor levels, and does not claim to be the actual signed/ramified design's `i ∘ π` or α. The resulting injection can be consumed for any subfamily of those slices. The full actual signed/ramified design identification, cell/image flatness, nullity, gaps⁺/holes⁺, α-ABH, Casson standardness, DET and proper product remain separate.

## Execution and write scope

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`.
Exclusive new source: `research/git_claude/shrinking/WhiteheadLimitQuotient.lean`; own build/receipt and handoff only. Original frozen sources read-only. Import the packet contract directly from its object directory or copy it verbatim into the exclusive scope with its origin SHA recorded; do not rewrite the target as a weaker theorem.

Official Lean 4.35.0, same small author object bank. For the packet import append
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/prototype_outer_induction_contract/objects` to the known LEAN_PATH (before the rest is safest). Existing script:
`bash research/git_claude/shrinking/whitehead-spanning-disk-build/leancheck-upper-diagonal-path.sh /absolute/path/WhiteheadLimitQuotient.lean`
will need that packet directory added to its local environment without changing frozen scripts, or use the packet compile.py/environment as a template with own cwd/objects. Do not recompile the old library.

Run author compilation and the two terminal `#print axioms` queries; commit actual proofs, then handoff with proof SHA, compiler exit/log and unresolved assumptions. Continue CP2 immediately after CP1; no ordinary peer-review wait. If either target is wrong, give the precise failed obligation rather than silently weakening it.
