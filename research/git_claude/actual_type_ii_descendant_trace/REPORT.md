# CL-ACTUAL-TYPE-II-DESCENDANT-TRACE: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_descendant_trace/`. This task was dispatched by Codex root in
`integration 28088cb39`. The freeze commit is `7a627203c`.

## Result

The frozen `descendantTraceTarget` (`TypeIIDescendantTraceTarget.lean`, sha256 `12b8a425…`) is proved as
`descendantTrace_holds`, with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

**Setting.** These are the ORIGINAL objects: `T`, `D`, `w : Vertex T (D + 1)`, a level `L`, and EVERY finite depth
`j`. The descendants are `Desc j = {v : Vertex T (D + 1 + (j + 1)) // ancestor T (D + 1) (j + 1) v = w}`, and
`par j` is the literal `T.children` projection. The pieces are
`descPiece j (h, v) = hatch h ∩ sourceRead T D w L ⁻¹' tubeOf T (D + 1 + (j + 1)) v.val`. They use the SAME original
hatches and the SAME `sourceRead` as the first height.

1. Every piece is compact and lies in the interior of the SAME original hatch.
2. Pieces of unequal indices `Bool × Desc j` are disjoint.
3. On `truncDisk 2`, a source point is read into a descendant tube iff it lies in one of that descendant's pieces.
4. **Nesting.** `descPiece (j + 1) (h, v) ⊆ interior (descPiece j (h, par j v))`, in the source topology of
   `ℝ × ℝ`.
5. At depth 0, the canonical vertex-keeping `Desc 0 ≃ Succ` identifies the pieces with the first-height
   `successorPiece`, by `rfl`.

Empty pieces are allowed. No containment, diameter, limit or fiber hypothesis is used.

## Proof

1. **Strictness at every depth** (`desc_strict`). `stdPath_ancestor` and the ancestor proof write a descendant point
   as `stdPath T (D + 1) w (relStd … a)`. `relStd_succ_interior` gives its normal norm `< 2`.
2. **Pieces, trace, compactness, disjointness.** These are the first-height arguments, with this strictness. The
   first-height lemmas are reused, not duplicated: `sourceRead_tube`, `continuousOn_sourceRead`, the affine hatch
   maps, `truncEdge_eq_range` and `toPair_injective`.
   - The disk-framed read has old norm `‖ζ‖`. So the edge is excluded, and hatch points have `‖z‖ < 2`.
   - Disjointness is `disjoint_stdPath` at depth `D + 1 + (j + 1)`.
3. **Nesting** (`desc_nested`).
   - **The parent open set** is `U = toPair '' (stdPath (par v) '' interiorP)`. It is open by `isOpen_toPair_image`,
     which is invariance of domain read in `S¹ × ℂ` via `isOpen_image_openTorus` of `DepthTubes`.
     `stdPath_deep_interior` gives the strict norm of every deep `stdPath`.
   - **`U` lies in the parent tube** and contains the child read: by `stdPath_succ` (`rfl`), the child is
     `stdPath (par v) (stdPattern … a)`, and `stdPattern_interior` applies.
   - **Local continuity.** `sourceRead` is continuous at points of the open hatch interior
     (`continuousOn_sourceRead` on `spanDomain`). The preimage of `U`, intersected with the open hatch interior, is
     an open neighbourhood inside the parent piece.
   - Global continuity of `stagePlacement` / `sourceRead` is never used.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings). All use environment sha256 `a3dd23e3…`. It includes this
scope's regenerated Mathlib union overlay (certificate `1a17cfdf…`, `environment/make_mathlib_overlay.py`).

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIDescendantTraceTarget (frozen, rechecked OK) | `-001` | 3.45 GB | 4 s |
| TypeIIDescendantTrace | `-001` | 3.60 GB | 16 s |
| AuditTypeIIDescendantTrace | `-001` | 4.37 GB | 132 s |

**Development probe.** All 4 probe runs are archived. Run 002 failed: `obtain` cleared the piece hypothesis before
its interior was taken. The fix was to reorder.

## Audit (`AuditTypeIIDescendantTrace-001`)

- **Origin of names.** The frozen target and 21 consumed original declarations come from their original modules.
  These include `ancestor`, `relStd`, `stdPath_ancestor`, `relStd_succ_interior`, `stdPattern_interior`,
  `stdPath_succ_interior`, `isOpen_image_openTorus` and `disjoint_stdPath` (`DepthTubes`); the hatch apply lemmas;
  `truncDisk_inter_preimage`; `spanMap_innerCircleMap`; and the first-height and stage-placement suppliers.
- **std3 and safety.** All 26 owned declarations pass std3 with no unsafe/partial/implementedBy: 6 in the target
  module and 20 in the proof module.
- **Exact type.** The proof has exactly the frozen target type.
- **Direct consumption.** 22 pairs are checked, following generated auxiliary proofs.
- **Owned supplier frontier.** 20 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87553 names and 1003 project modules. Three supplier-internal "Shrink" modules
  are reported, as in S3.
- **Raw consumer.** `exact_raw_descendant_trace` is written with the literal `ancestor`, the literal hatches, the
  literal tubes `toPair '' range (stdPath …)` and the literal `T.children` parent. For every `j`:
  - each descendant trace on the truncated disk lies in a hatch;
  - each depth-`(j + 2)` hatch trace lies in the source interior of its parent's trace in the same hatch.

## Commits

| commit | content |
|---|---|
| `7a627203c` | ACK of root `28088cb39`, environment, frozen target with receipt `-001` |
| (this commit) | Proof, audit, their `-001` receipts, REPORT, MANIFEST and the probe archive |

## Next (root, `28088cb39`), not claimed

The real next consumer is `exists_relevel_finset` at an arbitrary `j`. Its open rooms are the parent interiors, its
compact disjoint pieces are the child pieces, and the SAME prior height is constant on the parents. The initial
`θ₁` / `a` / `δ` come from the first-height and margin packet.

A future iteration must keep the total perturbation budget below `W − w₀`, for the exact original box and clasp.

Not claimed:
- the summable-error all-depth height limit, and diameter decay;
- the shared-prefix spatial Cantor coding;
- the hairs, relative Lemma 8.1 and Step 3;
- Casson standardness, DET or Poincaré.

The original 4D topological Poincaré theorem remains INCOMPLETE.
