# CL-CORRECTED-NATIVE-BOUNDARY: corrected-model physical boundary, checkpoints 1–3 (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/corrected_native_boundary/`. Dispatch `1c5c9ffcc`, supplement `baca37b97`.

**Status.** All three checkpoints are proved as **Final** theorems. None takes a Core parameter or any
added hypothesis. They are AUTHOR_COMPILED and pass the all-owned gate. Nothing has been independently
reviewed.

Nothing outside this scope was changed:
- raw `CandidateTargets`, stable435 and every earlier source are untouched;
- `casson_pair_reduction` (`652999694`), the plan (`3150fcc9d`) and `raw_one_kink_framing` (`6aa89c193`)
  are preserved.

## Commits

| Commit | Content |
|---|---|
| `527cfcb81` | CP1 Target frozen: `parentBoundaryTarget`, sha256 `4343e40b…` |
| `4ce0ec1ec` | CP1 proof `parentBoundary`, with its gate |
| `f60554c90` | CP2 Target frozen: `nodeBoundaryTarget`, sha256 `2247d768…`; node environment |
| `1108bbf4e` | CP2 proof `nodeBoundary`, with its gate |
| `84c698fa0` | CP3 Target frozen: `blockUnionBoundaryTarget` (hash in `TARGET_FREEZE.sha256`) |
| this commit | CP3 proof `blockUnionBoundary`, the combined gate and this report |

`shasum -c TARGET_FREEZE.sha256` is OK for all three Targets.

## Results

### CP1, `parentBoundary : parentBoundaryTarget`

For all `n` (`n = 0` included), all signs, and every point `p` of the WHOLE original unfilled
parent (not the localized `filledBlock`):

  `ArbitraryTree.block sign p ∈ compactBoundary n ↔ p ∈ FiniteKinkBoundary.boundarySet sign ∧ p ∉ outgoingOpen sign`.

Here `outgoingOpen` is the union of the explicit zero-child generator images at normal norm `< normalRadius`.

**Host points.** `finitePair_host` writes `block` in literal host coordinates with a normal phase
rotation, so the boundary is exactly the literal outside boundary. The host misses every tube
(`hostIn_ne_tube`).

**Block points `ArbitraryFinite.block sign k y`.** The argument chains six steps:
1. `ActualMultiChildFramed.block_mem_boundary_iff`;
2. the outer-torus formula of `localPair` (`localPair_normal_iff`);
3. invariance of the bidisk boundary between `localPair` and the one-kink `cancellation`
   (`localPair_bidisk_iff`, via `homeomorph_mem_bidiskBoundary_iff`);
4. **new:** the one-kink filled boundary of a parent point in PLUMBING coordinates
   (`lower_mem_filledBoundary_iff_space`). It is derived from cut-ball CP2, plus
   `cutBall_boundary_iff` off the feet, plus a co-core computation on the feet;
5. **new:** single versus multi boundary along the block embedding (`kinkBlock_mem_boundarySet_iff`).
   The open single outer torus is exactly the host interface;
6. **new:** the open outgoing trace equals the open restricted tube (`kinkBlock_mem_outgoingOpen_iff`).

### CP2, `nodeBoundary : nodeBoundaryTarget`

For every `LevelTree`, depth, vertex and original point:

  `nodeBlock T d v p ∈ compactBoundary (rootN T) ↔ p ∈ nodeKeptBoundary T d v`,

where `nodeKeptBoundary` is `boundarySet`, minus `outgoingOpen`, minus the open incoming trace
(corrected outer mark at normal norm `< normalRadius`) when `d ≠ 0`. It is defined from original
block data. The root attaching torus is retained whole.

- **Inputs consumed, not rebuilt:**
  - the existing `ActualBoundaryTrace.nodeEmbedding_zero_mem_iff` and `nodeEmbedding_mem_boundary_iff`
    (`actual_4d_boundary_trace`);
  - these rest on the whole-closed-cap law `CapBoundaryTrace.cap_mem_boundary_iff`, as directed by
    `baca37b97`.
- **New finite step:**
  - `block_incoming_iff`: on the parent, the open literal outer torus is the open incoming trace;
  - `block_normal_iff`.
- `outgoingOpen_eq_rescaled` shows the outgoing traces are the same for every child-count
  normalization.
- DS205's wrapper was neither needed nor duplicated.
- **No missing rim condition was found.** Rim points (normal norm `= normalRadius`) of both the
  incoming and the outgoing tori are kept, and the law holds on them.

### CP3, `blockUnionBoundary : blockUnionBoundaryTarget`

On the EXISTING `InfiniteCorrected.BlockUnion T`,

  `⋃ d, ⋃ v, blockIn T d v '' nodeKeptBoundary T d v = homeomorph T ⁻¹' {x | x.val ∈ compactBoundary (rootN T)}`.

The left side is built from original node boundaries, not as a preimage. The proof uses quotient
surjectivity, `homeomorph_block` (`rfl`) and CP2. `rootOuter_mem_correctedPhysicalBoundary` shows the
whole root attaching torus lies in this physical boundary.

## Receipts

All builds used official Lean 4.35.0 via `environment/build.py`, under the self-watchdog. Failed logs
and source snapshots are kept.

| Receipt | Exit | Notes |
|---|---|---|
| `CorrectedNativeBoundaryTarget-001` | 0 | |
| `CorrectedNativeBoundary-001` | 1 | Kept. Two `congrArg` elaborations. |
| `CorrectedNativeBoundary-002` | 0 | |
| `AuditCorrectedNativeBoundary-001` | 0 | 28 declarations; EXACT_RAW_CONSUMER_PASS |
| `CorrectedNodeBoundaryTarget-001` | 0 | |
| `CorrectedNodeBoundary-001` | 0 | One deprecation warning. |
| `CorrectedNodeBoundary-002` | 0 | Empty log. |
| `AuditCorrectedNodeBoundary-001` | 0 | 38 declarations; EXACT_RAW_CONSUMER_PASS |
| `CorrectedNodeUnionTarget-001` | 0 | |
| `CorrectedNodeUnion-001` | 0 | |
| `AuditCorrectedNodeUnion-001` | 1 | Kept. The gate correctly REJECTED a consumer whose proof failed to elaborate (`sorryAx`). |
| `AuditCorrectedNodeUnion-002` | 0 | |

`AuditCorrectedNodeUnion-002` prints:
- `CORRECTED_NATIVE_BOUNDARY_CP123_ALL_OWNED_STD3_SAFETY_PASS`. It covers 42 owned declarations over
  six modules, private and generated ones included, all std3, with no owned axiom, unsafe, partial or
  implementedBy.
- `CORRECTED_NODE_UNION_EXACT_RAW_CONSUMER_PASS`.

The CP1 and CP2 audits print their own exact raw consumers. Each spells out the literal norm predicate
on `nodeEmbedding (finitePair (parentIn p))` and the literal explicit and corrected maps.

**Environment.**
- CP1 uses `environment/environment.json`, the LEAN_PATH of `multichild_framed/compile-mc.sh`.
- CP2 and CP3 use `environment/environment_node.json`, the LEAN_PATH of
  `actual_4d_boundary_trace/compile-bt.sh`. Both are prefixed by this scope's objects.
- `environment/shadow_check_node.txt` records that all 9600 modules resolved by the CP1 path resolve to
  byte-identical `.olean` files under the node path. The only exception is an unused top-level
  `Audit.olean`.
- `build.py` was minimally extended: an allowed-module list, and routing of `*Node*` modules to the node
  environment.

## Honest scope

This is a **corrected-model** boundary qualification only. It is not a CH retarget and not a statement
about the raw candidate.

Raw `CoreCassonTarget.CandidateCassonSpace` / `candidate_cassonHandle_standard` are untouched. Transferring
to them still needs a genuine raw/corrected comparison: block homeomorphisms with both seam equations,
root attaching and boundary compatibility, descending through both relations.

My earlier remark that `Classical.choose` makes the raw one-kink target non-derivable is an unproved
meta-argument. It is NOT counted as a refutation.

Not proved here:
- that the root residual complement is open, and half-space charts;
- the corrected retained space (BlockUnion minus the physical boundary, keeping the open root
  attaching region);
- β/design data, gaps⁺, Edwards shrinking, Casson standardness, DET and the original theorem.

## Next dispatchable leaves

1. **Corrected retained space (M).**
   - Define `correctedRetained T := (correctedPhysicalBoundary T ∖ rootOpenAttach T)ᶜ` in `BlockUnion T`.
   - Prove it is homeomorphic, through `homeomorph`, to `Complement T` minus the literal root boundary
     except the open root attaching region.
   - `Complement T` is open in the compact root handle, since `limitSet` is compact and hence closed.
     So interior points get Euclidean charts and the root attaching region gets half-space charts by
     restriction.
2. **A separately frozen corrected candidate pair target (S to state).** This is the leader's
   decision. Example: `correctedRetained T ≃ₜ StandardOpenHandle` with the root attaching region
   matched, kept beside the named raw/corrected comparison gap.
3. **Raw/corrected comparison producer (L).** Per-node block homeomorphisms with seam equations that
   descend through `Edge` and the raw relation. It may need a model decision on the raw old tube
   (see `raw_one_kink_framing`).
4. **β data on the corrected candidate (XL).** Feeds `cassonPairReduction` if it is restated on the
   corrected space.
