# REPORT — CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR

Contract: integration `6e7bb844f`, `coord/lead/tasks/CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR/TASK.md`. Author:
Claude-Q, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_stage_positive_boundary_successor/`.
Commits: ACK `2b1ae6518`, freeze `c46204a4e`, proof `277c1cada`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualStagePositiveSuccessorNext.stagePositiveSuccessorTarget` (sha `c197aad4`) is
PROVED, with NO success, presentation, chart or closure input:
`Poincare4D.ActualStagePositiveSuccessorProof.stagePositiveSuccessorTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `8e6c0a9c`).

Literal sets (frozen):
- `newOpenMarks T n := {a : NewMarks T n | ‖(a.2.2 : Plane)‖ < normalRadius}`;
- `oldPositiveCut T n := positiveBoundary T n \ nextAttach T n '' newOpenMarks T n`.

For EVERY original `T`, `n` (`n = 0` and zero kinks included):
1. `old_preimage`: `stageMap T (Nat.le_succ n) ⁻¹' positiveBoundary T (n+1) = oldPositiveCut T n`.
2. `new_preimage`: for every `w`, `stageBlock T (n+1) (n+1) le_rfl w ⁻¹' positiveBoundary T (n+1) =
   ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)`. That is root's existing single-block positive
   boundary; the namespace was checked and it is not redefined.
3. `cover`: `positiveBoundary T (n+1) = stageMap '' oldPositiveCut ∪ ⋃ w, stageBlock (n+1) (n+1) w '' blockPositive`.
4. `old_closed`: `IsClosed (oldPositiveCut T n)`. The restricted map `MapsTo.restrict (stageMap …)` into
   `positiveBoundary T (n+1)` is a closed embedding. For every child `w`, `IsClosed (blockPositive w)`, and its
   restricted `stageBlock` map into `positiveBoundary T (n+1)` is a closed embedding.

The WHOLE open normal interior of the new marks is removed; the rim is retained.

## Route

- **`positiveBoundary_eq`** (all heights): `positiveBoundary T m = retainedStageBoundary T m \ stageRootMark T m ''
  {‖a.2‖ < normalRadius}`. It comes from the generic `closure_sdiff_range_eq` (closed `B`, exact rim law on
  `range c`), root's `isClosed_retainedStageBoundary`, and my all-height corner rim iff
  (`rootMark_mem_positiveBoundary_iff`, `1c05fca8c`). This is the contract's suggested lemma, proved rather than
  assumed.
- **`blockPositive_eq`**: `ActualReembeddingContract.positiveBoundary sign = incomingKept sign`, by the same lemma and my
  `block_rim_iff` (root's block corner).
- **Clause 1**, checked per prefix representative `(d,v,p)` with `stageMap_block` = `rfl` and `stageBlock_mem_iff` at
  both heights:
  - `d < n`: `keptBlock` is unchanged (`keptBlock_succ_of_lt`), and such a point is never in
    `nextAttach '' newOpenMarks` (`lower_not_mem_open`: classification plus `adjacent_block_equal_iff` would make an
    explicit port equal a corrected point, contradicting `explicit_ne_corrected`).
  - `d = n`: the only new condition is `keptParent` (`keptBlock_succ_top`). By root's
    `explicit_mem_keptParent_other_count_iff` and the literal port transport `nextAttach_childVertex`, it removes
    EXACTLY `nextAttach '' newOpenMarks` (`top_mem_open_iff`).
  - The open root interior commutes with `stageMap` (`stageMap_rootMark`, injectivity).
- **Clause 2**: `keptBlock (n+1) (n+1) w = incomingKept`. The open root interior never meets a level `n+1` block,
  because the whole root face lies in my OPEN off-seam root patch (`rootMark_mem_offSeamSet`).
- **Clause 3**: root's `surjective_fold`.
- **Clause 4**: a preimage of a closure; `isClosedEmbedding_mapsTo_restrict` (closed embedding, closed source,
  `MapsTo`).

I did not reprove or edit the corner, the atlas, or any root object. No ray construction and no MC input.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| StagePositiveSuccessorTarget | -001 exit 0, 0 warnings | c197aad4 | cb388a50 |
| StagePositiveSuccessorRaw | -001 exit 0, 0 warnings | 8e6c0a9c | a2a6390f |
| StagePositiveSuccessor | -001 exit 0, 0 warnings | 6ae540ff | bc4cc73a |
| GateStagePositiveSuccessor | -001 **exit 1 (kept)**; -002 exit 0, 0 warnings | 31616cf3 | 8b5188f1 |

- Environment sha `3114fddd…`, in order:
  - own objects;
  - my corner (`1c05fca8c`) and atlas (`4f238add9`) objects;
  - root's successor objects (`1ad4c5ef`/`ba796c212`);
  - root's EXACT 37-entry MC `LEAN_PATH`.

  Before using it I checked that all 9,131 modules of root's successor environment resolve to the identical file.
- Root's MC target (source and olean) and the successor target olean are unchanged since my freeze.
- Pins are in `SUPPLIER_PINS.json` (20 supplier objects).

Gate-002 results:
- **ALL34**: 34 owned declarations (private 0, generated 8), all with TRANSITIVE std3 axioms. No owned axiom; no
  unsafe, partial or implementedBy declaration.
- Producer closure: 82,219 constants.
- **USES**: root's `positiveBoundary`, `nextAttach`, `stageMap`, `ActualReembeddingContract.positiveBoundary`; my
  `rootMark_mem_positiveBoundary_iff`, `block_rim_iff`, `rootMark_mem_offSeamSet`; root's block corner,
  `stageBlock_mem_iff`, `isClosed_retainedStageBoundary`, `explicit_mem_keptParent_other_count_iff`,
  `explicit_ne_corrected`, `surjective_fold`; `isClosedEmbedding_stageMap/stageBlock`; `adjacent_block_equal_iff`.
- **AVOIDS** the MC presentation's `corner_eq` and the MC target. Root's live MC and ray modules (`Geometry`, `Rays`,
  `MappingCylinderTransport`, `Checkpoint`, `SuccessorSpine`, `Zero`, `ZeroGeometry`) are not imported.

**Gate-001 failure, and the exact refinement (disclosed).** The clause inherited from my corner gate, "the frozen
target's closure has no collaring-type name", threw on `ConnellyCollaring.negativeTimeHomeomorph_zero`. Probe 007
traced the cause: the target literally names root's ORIGINAL `stageMap`, whose well-definedness proof
(`generated_prefixMap` → `correctedFiniteRelationTarget_holds`) depends on canonical `nodeBlock`, which brings in the
168 proved collaring names. Gate-002 refines the clause instead of removing it:
- my owned definitions `oldPositiveCut` and `newOpenMarks` have NONE;
- every such name in the frozen target's closure lies in `closure(stageMap)` AND `closure(nodeBlock)` (168/168).

The producer-closure check (168, all via `nodeBlock`, no direct owned reference) is unchanged.

Development: 7 probe runs in `build/probes/`, 3 of them failing (see `PROBE_PROVENANCE.md`).

## Not claimed

Positive-time unique rays (root), the full Stage MC, smooth/Kirby structure, 4.3–5.1, infinite Casson, DET and the
product all remain open. The original theorem is incomplete. There is no completion percentage.
