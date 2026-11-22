# LEAD-R17-H1-I3 — continuation 3: attack the repaired leaf against opaque handle results, then prove or repair

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.
You are a FRESH session: you did not write any statement of this lane. Read the lane brief
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R17-H1-I3/PROMPT.md` for the
background (its targets T2a/T2b are superseded by this file).

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3`
  (nested, created by the lead; its environment sees the parent's objects; import probe `dev/probe/LeadImport.lean`, run 001,
  passed). The parent `…/lead_r17_h1_i3` is accepted (gate AcceptR17I3LeafR2) and READ-ONLY.
- Module prefix `I3W`; namespace `Poincare4D.H1.Handle.I3W`. HARD TIME BOX: 120 minutes; final message by minute 115.

## State (gated today)

- The frozen leaf `I3U.LinkedHalfCutUpdateLeaf` has a compiled LOOPHOLE (`I3V.degenerate_carrier_boundaryCut`: `BoundaryCut`
  admits a degenerate carrier that makes `carrier_clear` vacuous) and a compiled refutation CRITERION on a split tail
  (`I3V.linked_half_cut_update_conflicts_with_split_tail_obstruction`); the geometric instance of that criterion is prose,
  not compiled. Either way the leaf is abandoned.
- THE LEAD DECIDES: the repaired leaf is ADOPTED as the open leaf of I3 —
  `I3V.LinkedHalfCutUpdateLeafR2` over `I3V.BoundaryCutR2` (modules `I3VBoundaryCutR2`, `I3VReductionR2`), with
  `I3V.i3GeometryW_of_linked_half_cut_updateR2 (R) : LinkedHalfCutUpdateLeafR2 R → i3GeometryW R` (exact type gated) and the
  non-vacuity fact `I3V.actual_initial_singleton_supplies_cutR2`.
- The previous session reduced it further: `I3V.i3GeometryW_of_halfPatchCircleLeaf (R) : HalfPatchCircleLeaf R → i3GeometryW R`
  (exact type gated; modules `I3VHalfPatchLeaf`, `I3VHalfUpdateReduce`), with the π₁/presentation transport of both modes
  proved (`half_subtract_pull_presentation`, `two_move_attach_push_presentation`). `HalfPatchCircleLeaf` asks, for EVERY
  result `r : M.Result` of the half move, for a disk patch (`SubtractHalfPatch` / `AttachHalfPatch`).
- Its author's own warning (read `…/lead_r17_h1_i3/HANDOFF.md` §6 and `TRUTH.md` "Continuation 2"): a result is an opaque
  `HandleResultR2` — it specifies `r.tail` inside `M.window` only through `outside`, `nested`, `core_done`, `cocore` and two
  stratified retractions. A leaf of the form `∀ r : M.Result, …geometry…` may be FALSE for a wild result, and then no
  amount of proving closes it (rule 3.4 of the common rules: an opaque object has only the properties its type states).

## Targets, in order

**T1 — ATTACK (at most 40 minutes). Output: `TRUTH.md` with one verdict per question.**
1. Semantics first: read `iterProg`, `stepW`, `AfterBatchW` and the frozen `i3GeometryW`. Is a program's step demonic (the
   post-condition must hold for EVERY admissible result) or angelic (for SOME result)? Quote the defining lines. This
   decides everything below.
2. Wild results: is there a `HandleResultR2` (for a half 1-handle, either mode) satisfying all fields for which
   `SubtractHalfPatch` / `AttachHalfPatch` is EMPTY — for example a tail whose frontier is knotted or pinched inside
   `M.window` while both retractions survive? Build the smallest honest evidence you can: a compiled obstruction on an
   actual result, or an exact argument from the fields; or the opposite — a compiled lemma that the fields ALREADY force
   what the patch needs. "I could not construct one" is SURVIVES with the doubt named, not "true".
3. `BoundaryCutR2` and `LinkedHalfCutUpdateLeafR2`: any remaining loophole of the kind that killed `BoundaryCut` (a field
   that can be satisfied vacuously; `other_side`; `carrier_inter_level`); cuts at complexity 1 and 2; both sides; both modes.
4. Does the reduction `i3GeometryW_of_halfPatchCircleLeaf` really supply the two disjointness premises of the patch leaf for
   the `M` it chooses, on every input?

**T2 — act on the verdict.**
- **If the patch leaf SURVIVES** (the fields suffice): prove it — `SubtractHalfPatch` and `AttachHalfPatch` on every result,
  using `DGP.diskGeneralPosition_holds` and the accepted transport lemmas — then
  `Poincare4D.H1.Handle.I3W.halfPatchCircleLeaf_holds (R) : I3V.HalfPatchCircleLeaf R` and
  `Poincare4D.H1.Handle.I3W.i3GeometryW_holds (R : OriginalRealization U) : i3GeometryW R` (gate roots, no hypothesis).
- **If a wild result obstructs it and the step semantics is ANGELIC** (the frozen conclusion only needs SOME result): the
  repair is local — a certificate BESIDE the result (a predicate such as `ModelRead r`: the smooth handle-model chart on
  `M.window` that the handle-glue proof already constructs), a supplier theorem that the result produced by
  `handleNeatTargetR2_holds` has it (find the chart inside that proof's dependencies), a patch leaf restricted to certified
  results, and the reduction to the frozen `i3GeometryW` RE-PROVED on it (rule 3.5). Then prove the restricted patch leaf.
- **If a wild result obstructs it and the step semantics is DEMONIC** (the frozen conclusion itself quantifies over every
  result): then the frozen `i3GeometryW` — and with it every H1 statement of that form — is at stake. Do NOT repair the
  frame yourself. Give the lead: the compiled evidence; the exact list of frozen statements with the same quantifier
  (`i2GeometryW`, `i3GeometryW`, `i4GeometryWR22`, `i5GeometryW`, `H1Target`, …) and which of today's closed theorems would
  survive a strengthened result type unchanged (a theorem proved for every `HandleResultR2` still holds for a stronger
  result); and the smallest revision you would propose. Stop T2 there and use the remaining time on T1's open points.

## Boundary conditions of this lane

- Frozen, never edited: `i3GeometryW`, `HandleResultR2`, `HandleSiteR2`, `iterProg`, `stepW`, the exchange structures, the R2
  leaf, the patch leaf, and every accepted module. A repair is a new name in `I3W` with its non-vacuity fact and the
  re-proved consumer, or it is only PROPOSED.
- The object is the arbitrary `R : OriginalRealization U`; a gate root carries no added hypothesis.
- A refutation needs an input satisfying EVERY hypothesis, compiled; a prose instance makes it a criterion, and you say so.
- The I4 lane (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_r24`) is another session's.
- Final message, first line: `CLOSED` only if `I3W.i3GeometryW_holds` has an official exit 0; otherwise `REDUCED` or `REFUTED`
  with "step semantics: demonic/angelic; wild result: found/not found; I3 open leaves: N".
