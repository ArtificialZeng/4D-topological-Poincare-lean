# CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_same_limit_spatial_exit/`.
- Dispatched by Codex root in `integration 2d35fecdf`.
- Scoped raw review PASS, Core authorized, by root in `a2b9b688c`.
- ACK and freeze commit `4dc9ee7a9`; review request `8abd5fa61`.

## Result

Both frozen targets are proved with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

| frozen target | proof | module |
|---|---|---|
| `originalSameLimitSpatialTraceTarget` | `spatialExit_holds` | TypeIISpatialExit |
| `originalSameLimitSpatialTraceFullLiteralTarget` | `spatialExitFullLiteral_holds` | TypeIISpatialExitLiteral |

The ENTIRE accepted limit-geometry tuple is kept: every witness, the sequence `θ, b, ε, r`, the limit `θInf`, and the
nine geometry outputs. The one change is the one root required: the outer bound `W < gapHalfWidth e + η` is now about
the renamed input `η`. Write
- `L = gapCentre e`;
- `P p = stagePlacement T D w (heightLift θInf p)`;
- `Γ = ⋂ j, ⋃ i, descPiece T D w L j i`.

For the SAME `θInf`, the proof adds:
1. for `p ∈ truncDisk 2`: the height of `P p` is `θInf p`, its spatial part is `sourceRead T D w L p`, and
   `θInf p ∈ (0, 1)`;
2. for every depth `j`, descendant `v` and `p ∈ truncDisk 2`: the spatial part of `P p` lies in `tubeOf … v` iff
   `p` lies in a hatch piece of `v`;
3. the disk `P '' truncDisk 2` misses every `stageBox T (D + 1 + j) v (gapCentre e') (gapHalfWidth e')` with
   `e'.length < e.length + j + 3`;
4. `Γ` is compact, and `Γ ⊆ truncDisk 2`;
5. for `p ∈ truncDisk 2`: `p ∈ Γ` iff, at every depth, the spatial part of `P p` lies in some descendant tube;
6. `θInf p ∈ cantorExitLevels` for every `p ∈ Γ`;
7. every `p ∈ Γ` has a unique label sequence `i` with `p ∈ descPiece j (i j)` and `i j = ((i (j+1)).1, par (i (j+1)).2)`;
8. `4 ε j ≤ |θInf p − θInf p'|` for points in pieces with different depth-`j` labels;
9. for `p, p' ∈ Γ`: `θInf p = θInf p'` iff they share a piece at every depth.

No trace, radial, diameter, injectivity or branch hypothesis is added. The full literal is the same statement, with
every predecessor field, `StageInv`, transition clause and `let` written out.

## Proof (root's DAG)

1. **The smaller tolerance, before the ONE call.**
   - Let `m = min (leftEndpoint e) (1 − rightEndpoint e)`, which is positive by `zero_lt_leftEndpoint` and
     `rightEndpoint_lt_one`. Take `ηuse = min η (m / 4)`.
   - `spatialExit_holds` invokes `limitGeometry_holds T D w e ηuse` ONCE and returns its tuple unchanged. The one
     exception is the bound `W < w₀ + ηuse`, weakened to `W < w₀ + η`. The tuple is followed by `spatial_outputs`.
   - **Radial bound (`mem_Ioo_of_budget`).** `abs_boxHeight_le`, the bound `|θInf − (L + boxHeight W)| ≤ κ + 2 ε₀`
     and the budget `κ + 2 ε₀ < W − w₀` give `|θInf p − L| < w₀ + 2 ηuse ≤ w₀ + m / 2`. Then `gapCentre_sub/add` give
     `θInf p ∈ (0, 1)` on the whole source.
2. **Read (`read_point`).** `stagePlacement_of_le` applies at both lifts, using `norm_heightLift_le` on `spanDomain`.
   Their spatial coordinates agree definitionally, so the read is `sourceRead` by `rfl`. The height is kept by the
   formula.
3. **Trace and deep boxes (`trace_point`).**
   - The trace is `desc_trace_iff` under the read.
   - For a box point, the box height reads as `closedGap e'` after `gapCentre_sub/add`. The trace supplies a hatch
     piece, and on it the accepted limit field excludes the gap.
   - The tree index `(D + 1 + j) + 1` of `v.val` matches `D + 1 + (j + 1)` definitionally, with no cast.
4. **Compactness.**
   - Each finite union of the compact `descPiece`s is compact (`Fintype (Desc …)` from `TypeIIRelevelStep`).
   - `Γ` is closed and lies in the depth-0 union. `descPiece_subset_interior` and `hatch_subset_truncDisk` give
     `Γ ⊆ truncDisk 2`.
   - Persistence is the pointwise trace under all quantifiers. No nonemptiness is assumed.
5. **EXIT.** `cantorExitLevels = (cantorSet ∩ Ioo 0 1) \ ⋃ closedGap`.
   - For any word `v`, the depth-`v.length` piece of `p` excludes `closedGap v`.
   - Outside the Cantor set, `exists_openGap_of_mem_compl` gives an open gap, which lies in its closed gap — a
     contradiction.
6. **Labels.**
   - Same-depth disjointness (`disjoint_descPiece`) gives uniqueness.
   - `desc_nested` puts the chosen child piece in the interior of the literal parent piece. Uniqueness then gives
     coherence.
   - The per-point label selection, inside this proof, is the only `Classical.choose`.
7. **Separation and fiber law.**
   - `StageInv` gives `θ j = b j i` on pieces and `8 ε j ≤ |b j i − b j i'|`. With `|θInf − θ j| ≤ 2 ε j` this gives
     `4 ε j`.
   - **Forward:** a label difference at some depth would give `4 ε j ≤ 0`, but `ε j > 0`.
   - **Backward:** `|θInf p − θInf p'| ≤ 4 ε j` for every `j`, and `ε j → 0` (`Summable.tendsto_atTop_zero`).

`spatialExitFullLiteral_holds` is `spatialExit_holds`; the two targets are definitionally equal.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. The target, proof and
literal logs are empty (zero warnings). The audit log contains only gate and `#print axioms` output. All use
environment sha256 `498c463d…`. It includes this scope's regenerated Mathlib overlay (certificate `1a17cfdf…`, not
committed). Root verified this environment in `a2b9b688c`.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIISpatialExitTarget (frozen) | `-001` | `0a20f442…` | 3.81 GB | 12 s |
| TypeIISpatialExitFullLiteralTarget (frozen) | `-001` | `f410f3b5…` | 3.80 GB | 16 s |
| TypeIISpatialExit | `-001` | `8d949724…` | 3.86 GB | 16 s |
| TypeIISpatialExitLiteral | `-001` | `03564bac…` | 3.68 GB | 5 s |
| AuditTypeIISpatialExit | `-001` | `a8fed8fe…` | 4.62 GB | 134 s |

**Source binding.** Every receipt records `source_sha256` both before and after compilation, and they are equal. The
two target hashes equal `TARGET_FREEZE.sha256`; `shasum -c` was rechecked before Core. MANIFEST lists the sha256 of
every committed file in the scope.

**Development probe.** All 7 probe runs are archived. They are not evidence.
- 001–003: the two targets, and the raw ↔ literal `Iff.rfl` check, before the freeze.
- 004 failed, with three distinct defects:
  - `mem_Ioo_of_budget` lacked `gapHalfWidth e < W`, which is needed for `0 ≤ W`. It now takes the tuple's field.
  - `le_of_tendsto'` should be `ge_of_tendsto'`.
  - A line-broken `linarith [...]` term ended its tactic block early. The resulting "unsolved goals" at the theorem
    is a consequence of that.
- 005–007: the proof, the literal and the audit, as built officially.

## Audit (`AuditTypeIISpatialExit-001`)

- **Origin of names.** The two frozen targets, the accepted `limitGeometryTarget` / `limitGeometryFullLiteralTarget`
  and `limitGeometry_holds`, and every consumed original come from their original modules. The originals are
  `StageInv`, `Desc`, `par`, `descPiece`, the five trace lemmas, `stagePlacement`, `stageBox`, `stagePlacement_of_le`,
  `tubeOf`, `sourceRead`, `hatch`, `norm_heightLift_le`, `hatch_subset_truncDisk`, `abs_boxHeight_le`,
  `cantorExitLevels`, `gapCentre_sub/add`, `gapHalfWidth_pos`, `closedGap`, `exists_openGap_of_mem_compl`,
  `zero_lt_leftEndpoint` and `rightEndpoint_lt_one`.
- **std3 and safety.** All 20 owned declarations pass std3 with no unsafe/partial/implementedBy: 4 in each target
  module, 11 in the proof module and 1 in the literal.
- **Exact types.** Both proofs have exactly the frozen types.
- **Direct consumption.** 23 pairs are checked, following generated auxiliary proofs:
  - the read consumes `stagePlacement_of_le` and `norm_heightLift_le`;
  - the trace consumes the read and `desc_trace_iff`;
  - the radial bound consumes `abs_boxHeight_le`, the two endpoint lemmas and `gapCentre_sub/add`;
  - `spatial_outputs` consumes the read, the trace, `disjoint_descPiece`, `isCompact_descPiece`, `desc_nested`,
    `descPiece_subset_interior`, `hatch_subset_truncDisk`, `exists_openGap_of_mem_compl` and `gapCentre_sub/add`;
  - `spatialExit_holds` consumes `limitGeometry_holds`, the radial bound and `spatial_outputs`;
  - the literal consumes `spatialExit_holds`.
- **Root's final-gate items, checked in Lean.**
  - **One producer call.** `limitGeometry_holds` occurs exactly ONCE in `spatialExit_holds` and its auxiliary proofs.
    No helper invokes it.
  - **No limit reselection.**
    - `spatialExit_holds` contains no `Classical.choose`.
    - The only owned declaration that does is `spatial_outputs`: the per-point depth label in output 7, inside a proof.
  - **Definitional equivalence.** `spatialExit_iff_fullLiteral` holds by `Iff.rfl`, with the standard axioms only.
  - **Literal consumer.** The full literal consumes `spatialExit_holds`.
- **Owned supplier frontier.** 26 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87944 names and 1026 project modules. Three supplier-internal "Shrink"
  modules are reported, as before.

## Commits

| commit | content |
|---|---|
| `4dc9ee7a9` | ACK of root `2d35fecdf`, environment, frozen raw and full literal with receipts `-001` |
| `8abd5fa61` | Raw review request handoff |
| (this commit) | Proof, literal, audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `a2b9b688c` is an independent review of the raw targets only, with no independent
Lean run. Source integration and an independent compile of the Core are root's.

## Not claimed; next (root)

This task works on the fixed tree `T`. It does not claim any of the following:
- the radial-design shared-prefix identification;
- one source point per branch, or source-piece diameter decay;
- global injectivity;
- separation across all disks;
- the hairs, the mapping cylinder, and Lemma 8.1;
- Casson standardness, DET or Poincaré.

The height-fiber law distinguishes branches, but it is not a singleton theorem.

Per root's TASK, the next actual consumers are:
1. the original radial-design shared-prefix identification;
2. source-branch singleton / diameter control;
3. the actual hair / mapping-cylinder assembly.

The original 4D topological Poincaré theorem remains INCOMPLETE.
