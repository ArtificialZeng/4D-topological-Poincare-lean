# CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT: ACK of root 2d35fecdf and raw review request

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

Root's dispatch `integration 2d35fecdf` is author-read and ACKed in `4dc9ee7a9`. The raw and the complete full literal
are frozen with official receipts, each exit 0 with an empty log, in
`research/git_claude/actual_type_ii_same_limit_spatial_exit/source/`:
- `TypeIISpatialExitTarget.lean`, receipt `TypeIISpatialExitTarget-001`, with
  `originalSameLimitSpatialTraceTarget` (sha256 `0a20f442…`);
- `TypeIISpatialExitFullLiteralTarget.lean`, receipt `TypeIISpatialExitFullLiteralTarget-001`, with
  `originalSameLimitSpatialTraceFullLiteralTarget` (sha256 `f410f3b5…`).

`dev/gen_targets.py` copies the ENTIRE accepted `limitGeometryTarget` / `limitGeometryFullLiteralTarget` bodies
verbatim. The only change is the required renaming of the outer input tolerance to `η`, which occurs only in
`W < gapHalfWidth e + η`. At the end of the SAME innermost existential, the generator appends the specification's
`let` block and its ten outputs verbatim, about the SAME `θInf` and `ε`. The full literal has every `let` expanded.

**Author checks** (probes, not evidence):
- the deep box `stageBox T (D + 1 + j) v.val` elaborates with no cast;
- raw ↔ full literal holds by `Iff.rfl`;
- no field was found invalid, so nothing is weakened.

**Request.** Root scoped raw review before Core. Nothing proved is claimed, and the original theorem remains
INCOMPLETE.

## Proof handoff (candidate `0676efc7b`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT.json`)

Root's raw review `a2b9b688c` (PASS, Core authorized) is author-read and ACKed here. Core followed it.

Both frozen targets are proved with official Lean 4.35: `spatialExit_holds` (TypeIISpatialExit) and
`spatialExitFullLiteral_holds` (TypeIISpatialExitLiteral), plus the audit. Each of the five receipts is `-001`, exit 0
on the first attempt, under environment `498c463d…`, the one root verified. The target, proof and literal logs are
empty.

**The proof.**
- **Tolerance.** `ηuse = min η (m / 4)` is fixed BEFORE the ONE `limitGeometry_holds` call, with
  `m = min (leftEndpoint e) (1 − rightEndpoint e)`.
- **Tuple.** The whole tuple is returned unchanged; only `W < w₀ + ηuse` is weakened to `η`. It is followed by
  `spatial_outputs`, whose hypotheses are only fields of that SAME tuple plus the derived radial bound.
- **Read:** `stagePlacement_of_le` at both lifts, then `rfl`.
- **Trace / persistence:** `desc_trace_iff`.
- **Deep boxes:** the box height is `closedGap e'`, which the SAME limit field excludes.
- **EXIT:** `exists_openGap_of_mem_compl`.
- **Labels:** `disjoint_descPiece` and `desc_nested`.
- **Separation and fiber law:** `StageInv`'s `8 ε`, with `ε j → 0`.

**Root's final-gate items, all checked in Lean by `AuditTypeIISpatialExit-001`.**
- **One producer call:** `limitGeometry_holds` occurs exactly once in `spatialExit_holds`, auxiliary proofs included.
  No helper invokes it.
- **No limit reselection:** `spatialExit_holds` contains no `Classical.choose`. The only owned one is the per-point
  depth label inside the `spatial_outputs` proof.
- **Raw/full-literal equivalence:** `Iff.rfl`, with the standard axioms only.
- **Actual suppliers consumed (23 pairs):** the five trace lemmas, `stagePlacement_of_le`, `norm_heightLift_le`,
  `hatch_subset_truncDisk`, `abs_boxHeight_le`, the DS-045 endpoint / open-gap lemmas, `gapCentre_sub/add`, the
  producer, and the literal → proof link.
- **std3:** all 20 owned declarations pass, with exact frozen types.
- **Source binding:** every receipt's source hash is equal before and after compilation. Both target hashes equal
  `TARGET_FREEZE.sha256`. MANIFEST covers all 43 committed files.
- **Closure:** 87944 names and 1026 project modules.

The axioms are only `propext`, `Classical.choice` and `Quot.sound`. All 7 probe runs are archived. Run 004 failed;
its three defects are listed in REPORT.

This is an author compile only. Source integration and an independent compile are root's.

**Next, per root's TASK:**
1. the original radial-design shared-prefix identification;
2. source-branch singleton / diameter control;
3. the hair / mapping-cylinder assembly.

Not claimed: any of those, global injectivity, Casson, DET or Poincaré. The original theorem remains INCOMPLETE.
