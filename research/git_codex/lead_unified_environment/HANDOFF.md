# LEAD-CX-UNIFY-ENV follow-up 2 handoff

Status **DONE**. Claude remains lead.

The sweep checked **79 unique roots** in **86 accepted root/environment pairs**. It also checked **60** roots available in `environment/repaired.json` and repeated **4** checks in the two locally repaired family environments.

The three original failing roots are listed below. All pass after the local environment repairs. Remaining failures number **0**.

- `Poincare4D.BlockSpineInstances.blockSpine`
- `Poincare4D.BlockSpineInstances.blockSpineOne`
- `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds`

**New rebuild count is 0.** The terminal repair reuses the single committed-source HornSpatial rebuild from follow-up 1. The spine gate repair selects the existing matching, source-bound PositiveGeometry object. The cumulative number of rebuilt modules in this scope remains one.

## Coverage and evidence

The inventory contains every accepted name from `lead_accept/*/build/*.log`, the lead's 41 declared `_holds` results in the requested ideal and terminal scopes, all seven specified disk-lane roots in their author environments, and the explicit author-environment blockSpine root. Four new CorrectedPresentation names appeared in a lead gate while the sweep ran and were included on discovery refresh. All seven disk-lane roots pass in their own accepted environments.

`SWEEP.md` contains one row per root, with every checked environment, constant count, unknown names, collectAxioms output, and PASS or FAIL. Full input provenance is `build/sweep/inventory.json`. Structured results are `own-results.json`, `repaired-results.json`, and `family-repaired-results.json` in that directory. Unknown-name records retain paths from the root and the referring module.

The sweep found 19 unique roots whose owning modules are absent from the pre-existing `repaired.json`. Each was checked in its accepted environment. Resolver evidence is in `build/sweep/unavailable-in-repaired.json`.

## Repairs

The lead's AcceptBlockSpine environment resolved `PositiveGeometry.olean` to `actual_positive_boundary_twist/objects`, ahead of the worker's `lead_block_spine/objects` file. Seven BlockSpineConstruction names were consequently absent. The author's blockSpine environment already selected the matching object and passed.

The local gate-family repair selects `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_block_spine/objects/PositiveGeometry.olean`, SHA256 `0cb45650741d92b02f6fedeb20453523e7d3917926d2c0e6e925818b0697dc40`. Its committed source is `ea1c9dae8e09f32f4b1b6b41c62c4319d97f02ea:research/git_codex/lead_block_spine/source/PositiveGeometry.lean` with SHA256 `dbcd388c1b5ae3b580e382938e798f0cae6e05771a5a9360996d00a4d5e2aaca`. The historical successful build receipt matches that source hash. The repaired gate passes blockSpine, blockSpineOne, and blockSpineZero.

The original terminal environment still selected HornRepresentativeExtension without its public wrappers. Its local family repair selects the already rebuilt object `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/objects/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean`, SHA256 `52cffbcaa173de4876dfaca0626e745617c4c8a4e3456d2cd1e2bda90302510a`, from committed source `8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe:stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`.

The exact local repaired configurations are listed below.

- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/environment/sweep_repairs/4a1b3ef784/environment.json`
- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/environment/sweep_repairs/1c2f061a34/environment.json`

`build/sweep/family-repairs.json` records each original and replacement object, its SHA256, and the accepted and repaired configurations. `build/sweep/repair-plan.json` records the empty additional-rebuild list and both reused objects. `sweep.py --phase all` regenerates the local family overlays.

## Runner and future gate

`walk.lean` traverses references from constant types and theorem, definition, and opaque values, including generated auxiliary declarations. Every visited name must exist. `collectAxioms` is recorded independently. The pinned implementation can ignore unknown names and imported cached summaries do not replace the explicit walk.

The reusable text snippet `closure_walk_gate.lean.txt` accepts an explicit root list. Its negative test rejects the original terminal environment on the missing closedRestrictionPoint name with exit 1. Its repaired test exits 0 and reports 91,925 visited constants. Receipts are `dev/probe/runs/sweep-gate-original-001.json` and `sweep-gate-repaired-001.json`.

Run from this scope.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 sweep.py --phase all --jobs 2
```

Every Lean process runs through `capped_lean.py`, using the pinned binary and 240 second / 8 GiB RSS limits. Maximum measured batch time is 70.386 seconds and maximum batch RSS is 5,461,440 KiB. No sweep invocation was watchdog-killed. The runner splits batches after a watchdog kill or an import failure and retains every attempt.

## Artifact hashes

`MANIFEST.sha256.json` covers all regular artifacts and the exact text of each symlink, excluding itself. Verify with `python3 hash_artifacts.py --verify`.

| Artifact | SHA256 |
|---|---|
| `SWEEP.md` | `22d9d2b9946c28d8923f392d8454eac83376519da11be67d094bb02091167033` |
| `sweep.py` | `3a1089e29dd8b6215051ea7e29360010f9d823107706d8d7ae44a5013ba720ed` |
| `walk.lean` | `b55e81cc9a3a5bf07a5e50cc0944dc6c7e5539448ad03a53044dc63ae6f71cff` |
| `closure_walk_gate.lean.txt` | `76e58f3219c62aa78b4698d4b5fb89764d5c903956f42cf010cbbde348e8600a` |
| `build/sweep/summary.json` | `710f35c82ab14f0d9d772ca75ce027ac107b41d9209766704ad9ed2f6de64231` |

The prior follow-up handoff is preserved in `build/sweep/HANDOFF-before-followup2.md`. All task writes remain inside this scope.
