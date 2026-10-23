# REPORT — CL-ACTUAL-FINITE-STAGE-ATLAS

Contract: integration `762e8acee`, `coord/lead/tasks/CL-ACTUAL-FINITE-STAGE-ATLAS/TASK.md`. Author: Claude-Q,
branch `agent/claude-q`, exclusive scope `research/git_claude/actual_finite_stage_atlas/`.
Commits: ACK `c3c89b095`, freeze `b94b1c86b`, proof `4f238add9`, then this report/handoff.

## Result

The FINAL frozen target `Poincare4D.ActualFiniteStageAtlasNext.finiteStageAtlasTarget` (sha `0a904ad1`) is PROVED,
with NO input: `Poincare4D.ActualFiniteStageAtlasProof.finiteStageAtlasTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`. It is compiled through the frozen `@exactRaw` (raw sha `77407de4`).
```
∀ (T : LevelTree) (N : ℕ) (x : Stage T N),
  ∃ e : OpenPartialHomeomorph (Stage T N) (EuclideanHalfSpace 4),
    x ∈ e.source ∧ HalfSpaceBoundaryRestriction.Compatible e (retainedStageBoundary T N)
```
- It covers every original `T` and `N`, including `N = 0` and zero-kink nodes; there is no special case.
- `Stage` and `retainedStageBoundary` are root's literal definitions (`d6dc3bf60`).
- It takes no atlas, embedding, neighbourhood, collar, boundary-correctness or success input.

**Root's star input is discharged.** The final theorem is literally
`finiteStageAssemblyTarget_holds starNeighborhoodTarget_holds`:
- my interim conditional assembly is the frozen `finiteStageAssemblyTarget := starNeighborhoodTarget → final`, compiled
  through `@exactConditionalRaw`;
- it is applied to root's PROVED `ActualStageStarNeighborhood.starNeighborhoodTarget_holds` (Codex proof `ce4bad56b`,
  handoff `62df57f25`), imported from root's `StageStarMain` object.

All 7 of root's final receipts verify against the objects I compiled with: receipt sha, live source sha, and live
olean sha = the receipt's recorded olean sha. Root's frozen `StageStarTarget` olean is byte-identical to the one
pinned at my freeze (`9da06976…`).

Consequences (`FiniteStageAtlas`), derived from the producer:
- `chartedSpace T N`: the chosen `ChartedSpace (EuclideanHalfSpace 4)`;
- `isManifold_zero`: `IsManifold (𝓡∂ 4) 0`;
- `manifoldBoundary_eq`: `(𝓡∂ 4).boundary (Stage T N) = retainedStageBoundary T N`, the SAME set;
- `manifoldInterior_eq`;
- `secondCountableSpace`.

The gate restates them together as `gate_consequences`.

## Division of work respected

I did not reprove or edit root's `starMap`, `starOpenSet` openness, whole-seam membership or boundary transport. I
import root's frozen `StageStarTarget` (definitions) and its proved `StageStarMain` (the producer) as compiled objects.

My parts were:
1. **Off-seam single-block open patches** (`StageOffSeam`).
   - `offSeamSet T N d v` is the complement of the union of all OTHER original block images. That union is finite
     (`Fin (N+1)`, `Vertex = Fin width`) and closed (ranges of root's closed embeddings), so the set is open.
   - It lies inside block `(d,v)`, because the blocks cover the quotient. The block restricted over it is an open
     embedding (`isOpenEmbedding_restrict`).
   - `offSeam_boundary_iff`: there, root's `retainedStageBoundary` is EXACTLY the block's physical boundary. A removed
     incoming piece (`correctedMark`, any parameter) is the parent's explicit point by `complete_corrected_seam`. A
     removed outgoing piece (`explicitAttachMap … k`, any parameter) is the child `childVertex k`'s corrected point
     (`explicit_mem_child_range`). Both lie in another block.
   - `offSeam_chart`: the block's own `FiniteKinkBoundary.exists_chart`, transported.
2. **Full cover** (`StageOffSeam`, `StageAtlasAssembly`).
   - Block classification in `Stage` comes from the canonical region lemmas: `same_level` (`disjoint_regions`),
     `adjacent_level` (`region_nested`, where the lower block is the parent) and `far_levels`
     (`block_not_mem_two_levels`).
   - `seam_mem_starOpenSet`: a point on a parent/child seam is in NO external block. A third block would collide
     with one of the two at distance 2, or coincide with a selected block.
   - `exists_compatible_chart`: an off-seam point gets the block chart; otherwise the point is on a seam inside the
     parent's star open set.
3. **Star charts** (`star_chart`): my corrected finite atlas (`23a1f4c23`) on the literal star
   `CorrectedNext (T.sign d v) (childCounts T d v) (childSigns T d v)` (that is root's `Star T d v`), transported
   through root's `fun x : E ⁻¹' starOpenSet => E x.val`. Compatibility comes from root's whole-source
   retained-boundary law. The rim is covered because my atlas covers it and root puts every whole seam inside
   `starOpenSet`.

No interface mismatch was found: root's `Star T d v`, `childCounts` and `childSigns` are exactly my atlas's
`CorrectedNext` arguments.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| FiniteStageAtlasTarget | -001 exit 0, 0 warnings | 0a904ad1 | ad215165 |
| FiniteStageAtlasRaw | -001 exit 0, 0 warnings | 77407de4 | 1bbf32c4 |
| StageOffSeam | -001 exit 0, 0 warnings | 3c23c23f | 6fee020e |
| StageAtlasAssembly | -001 exit 0, 0 warnings | 7b932d87 | 37f9b890 |
| FiniteStageAtlas | -001 exit 0, 0 warnings | f7e096b6 | f91a159d |
| GateFiniteStageAtlas | -001 **exit 1 (kept)**; -002 exit 0, 0 warnings | f040634e | 192b597e |

- Environment sha `77b7b91a…`: own objects, then my corrected-atlas objects, then root's EXACT 36-entry star
  `LEAN_PATH`. Before using it I checked that all 9,241 olean modules of my previous path resolve to the identical file.
- Pins are in `SUPPLIER_PINS.json`: 29 supplier objects, plus the root-star verification record.
- 9 development probe runs, 2 of them failing, are in `build/probes/` (see `PROBE_PROVENANCE.md`).

Gate-002 results:
- **ALL47** (Target 3, Raw 2, OffSeam 21, Assembly 5, Final 14, Gate 2): every owned declaration has transitive
  std3 axioms. No owned axiom; no unsafe, partial or implementedBy declaration.
- Producer closure: 82,074 constants.
- **USES**: root's `starNeighborhoodTarget_holds`, my `finiteStageAssemblyTarget_holds` and
  `correctedFiniteAtlasTarget_holds`, `retainedStageBoundary`, `stageBlock_mem_iff`, `complete_corrected_seam`,
  `isClosedEmbedding_stageBlock`, `disjoint_regions`, `region_nested`, `block_not_mem_two_levels`, `offSeam_chart`,
  `seam_mem_starOpenSet`, `FiniteKinkBoundary.exists_chart`, `AttachmentEdgeAtlas.edgeModel`.
- **AVOIDS**: the old finite atlas `FiniteKinkAttachmentAtlas.exists_compatible_chart`, `reparamHomeomorph`, and the
  old chosen tubes `FiniteKinkActualChildren.attachMap`.

**Gate-001 failure, and the replacement check (disclosed).** The blanket "no collaring name in the closure" check,
carried over from earlier tasks, threw on `Poincare4D.ConnellyCollaring.negativeTimeHomeomorph_zero`. Tracing
(probes 008/009) showed:
- 168 proved names from `CompactCollaring`, `CollarExtensionSpace`, `ClosedGraphReplacement` and related modules
  enter ONLY through the canonical original tree realization `CassonDesignRealization.ArbitraryTree.nodeBlock`;
- the contract-mandated closed-block and block-relation lemmas are built on it;
- they are also in root's retained-boundary theorem (`d6dc3bf60`) and root's star proof, but not in my corrected
  atlas;
- the frozen target, `Stage`, `stageBlock` and `retainedStageBoundary` contain none.

Gate-002 therefore replaces the blanket check by a STRICTER, exact one:
- the frozen targets' closures contain no collaring-type name;
- every such name in the producer closure is in the closure of `nodeBlock` (168/168);
- no owned declaration references one directly;
- any other regular-neighbourhood or transversality name still throws.

These are proved std3 theorems, not inputs.

## Not claimed

- Smooth structure or smooth transitions, Kirby zero-framing, framing comparisons.
- Lemma 4.3/4.4/5.1, mapping cylinder/annular shadows/reembedding, infinite Casson or controlled shrinking,
  Whitney/DET, proper infinite cancellation, the SAME-W product.
- The original theorem remains incomplete, and the milestone semantic review is separate.
- This is a C⁰ boundary-chart atlas on the original finite Stage. There is no overall completion percentage.
