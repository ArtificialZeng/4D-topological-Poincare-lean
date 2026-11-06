# CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_descendant_limit_geometry/`.
- Dispatched by Codex root in `integration 98701c2f4`.
- Scoped raw review PASS, Core authorized, by root in `b66f7c858`.
- Freeze commit `2b83d009a`.

## Result

Both frozen targets are proved with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

| frozen target | proof | module |
|---|---|---|
| `limitGeometryTarget` | `limitGeometry_holds` | TypeIILimitGeometry |
| `limitGeometryFullLiteralTarget` | `limitGeometryFullLiteral_holds` | TypeIILimitGeometryLiteral |

The ENTIRE accepted `relevelLimitBaseTarget` tuple is kept, with every field, sequence and limit. Write `L = gapCentre e`
and `w₀ = gapHalfWidth e`. About the SAME `θInf`, and with the SAME `W, κ, θ₁, J, Fdisk, E, ε₀`, the proof adds:
1. `|θInf p − (L + boxHeight W p)| ≤ κ + 2 ε₀` for every `p`;
2. `θInf p = L + boxHeight W p` outside both original hatch interiors;
3. the clasp: `θInf (r, 0) ≠ θInf (r + 2π, 0)` for `r ∈ [−1/8, 1/8]`;
4. `θInf = L` on `truncEdge 2`;
5. on `truncDisk 2`: (`spanMap p ∈ spanClosedTube 2` and `θInf p ∈ closedGap e`) iff `p ∈ truncEdge 2`;
6. `heightLift θInf '' spanDomain ⊆ E.source`, for the SAME `E`;
7. the pointwise marked rim:
   `stagePlacement T D w (heightLift θInf (innerCircleMap 2 u)) = ((Fdisk (u, two)).1, L, (Fdisk (u, two)).2)`;
8. `IsFlatTwoCell (stagePlacement T D w '' (heightLift θInf '' truncDisk 2))`;
9. that SAME physical disk meets `stageBox T D w L w₀` in exactly the range of the rim in item 7.

No clasp, flatness, mark or box hypothesis is added. The full literal is the same statement, with all predecessor
fields, `StageInv` and transition clauses inlined.

## Proof (root's DAG)

`limitGeometry_holds` invokes `relevelLimitBase_holds` ONCE. It destructures the whole tuple and returns it unchanged,
followed by `nine_outputs`. Every hypothesis of `nine_outputs` is a field of that SAME tuple:
- the strict budget `κ + 2 ε₀ < W − w₀`;
- `θ₁`'s base bound, its off-hatch equality and its edge value;
- the original box image `stagePlacement '' spanBox = stageBox`;
- `{‖x.2.2‖ ≤ 2} ⊆ E.source`, and `E = stagePlacement` there;
- the first-height rim of `θ₁`;
- `Continuous θInf`;
- the predecessor bound at index 0, using `θ 0 = θ₁` and `ε 0 = ε₀`;
- `θInf = θ₁` off both hatch interiors.

The nine outputs are proved as follows.
1. **Bound.** The index-0 bound `2 ε₀` plus `θ₁`'s `κ`, by the triangle inequality.
2. **Off the hatches.** `θInf = θ₁`, and `θ₁` equals the base there.
3. **Clasp.** This is the first-height four-case argument, rerun for `θInf`. Uniform closeness alone would not preserve
   arbitrary unequal values.
   - `boxHeight_clasp_nonpos`, `boxHeight_clasp_shift_nonneg` and `boxHeight_clasp_lt` give the base heights.
   - `clasp_not_mem_high` and `clasp_shift_not_mem_low` exclude the wrong hatches.
   - On the low hatch, the budget gives `θInf ≤ L − W + (κ + 2 ε₀)`. On the high hatch it gives
     `θInf ≥ L + W − (κ + 2 ε₀)`. Off both hatches, `θInf` is the base.
4. **Edge.** The edge misses both hatches (`not_mem_hatch_of_truncEdge`), and `boxHeight` vanishes there.
5. **Gap.**
   - `truncDisk_inter_preimage` splits the closed tube on the truncated disk into the edge, the low hatch and the high
     hatch.
   - The budget `κ + 2 ε₀ < W − w₀` puts the low and high values outside `[L − w₀, L + w₀] = closedGap e`.
   - The edge value is `gapCentre_mem_closedGap`.
6. **Room.** `norm_heightLift_le` bounds the third coordinate independently of the height. So the SAME `E` region
   contains the whole limit lift.
7. **Rim.** On the edge, `θInf = L = θ₁`, so `heightLift θInf = heightLift θ₁` at `innerCircleMap 2 u`
   (`truncEdge_eq_range`). The SAME first-height rim then applies.
8. **Flatness.**
   - The genuine `isFlatTwoCell_heightLift_truncDisk` applies, with `Continuous θInf` and the new clasp.
   - It is transported by the genuine `IsFlatTwoCell.image_of_openOn` under the SAME `E`: `E.open_source`,
     `E.continuousOn`, `E.injOn` and `E.isOpen_image_of_subset_source`.
   - `E = stagePlacement` on the region, so the images coincide.
9. **Box cut.**
   - `stagePlacement` is injective on `{‖x.2.2‖ ≤ 2}`, through `E.injOn` and the equality.
   - `InjOn.image_inter`, with `spanBox_subset_region`, turns the physical cut into the image of the source cut.
   - The source cut is `heightLift θInf '' truncEdge 2`, by the gap biconditional. Then `truncEdge_eq_range` and item 7
     give exactly the rim range.

`limitGeometryFullLiteral_holds` is `limitGeometry_holds`; the two targets are definitionally equal.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. The proof and literal logs
are empty (zero warnings). The audit log contains only gate and `#print axioms` output. All use environment sha256
`84308fc4…`, which includes this scope's regenerated Mathlib overlay (certificate `1a17cfdf…`, not committed).

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIILimitGeometryTarget (frozen) | `-001` | `ab44907a…` | 3.81 GB | 5 s |
| TypeIILimitGeometryFullLiteralTarget (frozen) | `-001` | `8761ff9e…` | 3.82 GB | 5 s |
| TypeIILimitGeometry | `-001` | `31aca62a…` | 3.85 GB | 23 s |
| TypeIILimitGeometryLiteral | `-001` | `480ad150…` | 3.74 GB | 5 s |
| AuditTypeIILimitGeometry | `-001` | `0f39c4bb…` | 4.61 GB | 137 s |

**Source binding.** Every receipt records `source_sha256` both before and after compilation, and they are equal. The
two target hashes equal `TARGET_FREEZE.sha256` and root's `b66f7c858` raw checks. MANIFEST lists the sha256 of every
committed file in the scope.

**Development probe.** All 7 probe runs are archived. They are not evidence.
- 003: an unused hypothesis `hWw` gave a linter warning. It was removed (run 004).
- 006: the first audit draft.
- 007: the official audit source. It adds the consumption of `boxHeight_clasp_nonpos`,
  `boxHeight_clasp_shift_nonneg` and `truncEdge_eq_range`.

## Audit (`AuditTypeIILimitGeometry-001`)

- **Origin of names.** The two frozen targets, the accepted `relevelLimitBaseTarget` / `relevelLimitFullLiteralTarget`
  and `relevelLimitBase_holds`, and every consumed supplier come from their original modules. The suppliers are the
  seven first-height lemmas plus `isFlatTwoCell_heightLift_truncDisk`, `IsFlatTwoCell.image_of_openOn`,
  `truncDisk_inter_preimage` and `boxHeight_clasp_lt`.
- **std3 and safety.** All 11 owned declarations pass std3 with no unsafe/partial/implementedBy: 4 in each target module,
  2 in the proof module and 1 in the literal.
- **Exact types.** Both proofs have exactly the frozen types.
- **Direct consumption.** 14 pairs are checked, following generated auxiliary proofs:
  - `nine_outputs` consumes `isFlatTwoCell_heightLift_truncDisk`, `IsFlatTwoCell.image_of_openOn`,
    `truncDisk_inter_preimage`, `boxHeight_clasp_lt`, `clasp_not_mem_high`, `clasp_shift_not_mem_low`,
    `not_mem_hatch_of_truncEdge`, `norm_heightLift_le`, `boxHeight_clasp_nonpos`, `boxHeight_clasp_shift_nonneg` and
    `truncEdge_eq_range`;
  - `limitGeometry_holds` consumes `relevelLimitBase_holds` and `nine_outputs`;
  - the literal consumes `limitGeometry_holds`.
- **Root's final-gate items, checked in Lean.**
  - **No reselection.** No owned proof declaration contains `Classical.choose`.
  - **One base invocation.** `relevelLimitBase_holds` occurs exactly ONCE in `limitGeometry_holds` and its auxiliary
    proofs.
  - **Definitional equivalence.** `limitGeometry_iff_fullLiteral : limitGeometryTarget ↔ limitGeometryFullLiteralTarget`
    holds by `Iff.rfl`, with only the standard axioms.
  - **Literal consumer.** The full literal consumes `limitGeometry_holds`.
- **Owned supplier frontier.** 25 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87918 names and 1024 project modules. Three supplier-internal "Shrink"
  modules are reported, as before.

## Commits

| commit | content |
|---|---|
| `2b83d009a` | ACK of root `98701c2f4`, environment, frozen raw and full literal with receipts `-001` |
| (this commit) | Proof, literal, audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `b66f7c858` is an independent source review of the raw targets only, with no
independent recompile. Source integration and an independent compile of the Core are root's.

## Not claimed; next (root)

This task does not claim any of the following:
- full Cantor EXIT values of `θInf`, or global injectivity;
- global diameter decay, and the shared-prefix identification;
- the hairs, the mapping cylinder, and Lemma 8.1;
- Casson standardness, DET or Poincaré.

The next consumer, per root's TASK, is the actual all-depth source/spatial identification. It is not a model-tree
replacement.

The original 4D topological Poincaré theorem remains INCOMPLETE.
