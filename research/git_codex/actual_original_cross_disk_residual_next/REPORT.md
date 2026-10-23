# Original protected-disk finite compact-obstacle residual capture

Status: actual proof and expanded raw original consumer compiled. The owned declaration gate is recorded in VERIFICATION.json. This is author verification, not an independent semantic audit. The earlier specification checkpoint is preserved verbatim in RESIDUAL_DAG_CHECKPOINT.md and CHECKPOINT.json.

## Exact completed result

`Poincare4D.ActualOriginalCrossDiskResidualNext.compactObstacleResidualTarget_holds` proves the following for a finite family of continuous maps `e_i : ℂ → X`, compact `K_i`, and one continuous original disk map `d` into a Hausdorff space. Given original frontier avoidance and an open neighborhood Ω of the whole source frontier, it constructs ONE open V containing that frontier, with compact closure contained in Ω and disjoint from every fixed obstacle image under d. For the exact residual `C = closedLens \ V` and permitted region `U = openLens \ closure V`, C is compact and contained in openLens, every original whole-source obstacle hit lies in C ∩ U, every actual RelativeReplacement relative to U equals d on closure V, and every new whole-source obstacle hit lies in C.

`originalProtectedCrossResidualTarget_holds` supplies that data from the literal original `ProtectedGenericDisk C F N`, taking `d = B.beta` and `Ω = planeCoordinates ⁻¹' interior B.K`. All original X, tube, arc, collar, filling, N, B, obstacle maps and compact sources are retained. Only original frontier avoidance is an explicit unsupplied geometric hypothesis; no successful new position, finiteness, replacement capture, or containment C ⊆ U is assumed.

`actual_original_protected_cross_residual` repeats the full original telescope literally. The audit checks definitional equality of its type, the implementation theorem's type, and the frozen original target.

The corollaries `CompactObstacleResidualData.finite_whole_hits` and `.finite_interior_hits` convert finite hits on the actual produced residual into finite hits on the full original closed or open lens for any actual relative replacement. They do not supply finite generic preparation themselves.

## How the proof works

The finite union `⋃ i, e_i '' K_i` is compact and hence closed. Its preimage complement intersected with Ω is open and contains the original entire frontier. The existing compact-neighborhood theorem produces V with compact closure in that intersection. Whole closed-lens points outside V lie in the lens interior; any original obstacle hit also avoids closure V. A relative replacement is fixed outside U, hence on closure V. A purported new hit in V therefore contradicts original avoidance. Empty obstacle families are admitted.

## Immediate real consumers

Root's fixed target-curve preparation can use `e_i z = γ_i z.re` with `K_i = Complex.ofReal '' Icc 0 1`. The general theorem needs only continuity; the original protected consumer accepts smooth e_i. For a whole-source old hit, `(R.old_movable i z hz hhit).2` directly supplies U-membership even when the perturbation producer uses C=S=closedLens. The original disk can then be repackaged through `protected_disk_of_actual_replacement`, preserving SAME C/F/N.

For fixed other disks, take their actual closed-lens compact source as K_i. The movable-coincidence finite preparation under development consumes old movability rather than the false C ⊆ U requirement. The resulting relative replacement's whole/interior hit finiteness follows from the proved corollaries. The prior stronger C ⊆ U producer is not silently substituted for this interface.

## Honest remaining obligations

- Root must supply actual frontier avoidance. Separate disk boundary separation alone does not exclude another disk's interior hitting this boundary.
- Arbitrary fixed target-curve avoidance and the full same-original family assembly remain separate tasks. The historical `fixedTargetCurveAvoidanceTarget`, `closedDiskCrossResidualTarget`, and `originalFamilyBoundaryAvoidanceTarget` are only compiled definitions here, not proved theorems.
- Simultaneous all-disk generic preparation, original hcross, mixed-family no-triples, q-other and exit conditions remain to be produced on the same family.
- Round-lens image equalities alone do not prove finite source preimages; the actual round-clock finite-fiber/injectivity statement is still required at that application.
- Embedded Whitney disks, prescribed framing, DET, and actual 2/3-handle cancellation are not proved by this packet. Full topological Poincare remains incomplete.

## Evidence and history

Frozen target hashes are in TARGET_FREEZE.json. Official source-bound build receipts, logs and source snapshots are under build/. Final successful attempts: OriginalCrossResidualTarget-003, CompactObstacleResidualTarget-001, CompactObstacleResidualCore-001, CompactObstacleResidualRaw-002, and the final AuditCompactObstacleResidual receipt recorded in VERIFICATION.json. All failed and warning-bearing prior attempts are retained and excluded from accepted evidence. No supplier was recompiled and no foreign mathematical source was modified.

Authorship: Codex, bounded original residual-capture assignment from root. No claim of independent review of this proof.
