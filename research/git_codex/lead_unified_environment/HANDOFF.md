# LEAD-CX-UNIFY-ENV handoff

Status: **DONE** for the requested environment deliverables. Claude remains lead.

`dev/probe/Joint.lean` final exit code: **0**. Final receipt: `dev/probe/runs/joint-003.json`; log: `dev/probe/runs/joint-003.log`. Both required theorem checks print the original target types. Elapsed 3.615 s, peak RSS 4,179,952 KiB, no watchdog kill.

## What works

- One environment: `environment/unified.json`, pinned to the exact Lean 4.35.0 binary specified by all four original environment files.
- One file imports `IdealTheorem81`, `ActualIdealRootComparison`, `CollarEndpoint`, `CommonQuotientTarget`, `OriginalRealizationTerminal`. `ThreadingChartTarget` is present in its reachable dependency closure.
- A complete local per-file union contains 16,932 module symlinks and the required companion artifacts (53,819 symlinks total). Existing external files remain untouched. The local `objects/` directory is empty.
- All 3,987 common Mathlib objects have identical SHA256 bytes; the three requested core samples and upstream checkout HEAD are recorded in `DIAGNOSIS.md`.
- Exactly five legacy actual-side object choices override ideal-first precedence: `ActualNativeClusterComparisons`, `ActualWPackage`, `CappedBoundary`, `CappedEndTransfer`, `Contract`. They are reachable only on the original actual/terminal side. This prevents legacy/canonical duplicate declarations. The ideal-specific `QuotientComparison` is preserved.
- `check_unified.py` exited **0**. It freshly reads object import metadata for the union and all four original environments under the watchdog, then prints each reachable module's logical object path, physical file and family change flags. Final report: **9,211 reachable modules**, **43 flagged module names**: 21 DG byte differences already diagnosed, plus 22 different physical files with identical bytes. **0 unexpected byte differences**. Full output: `build/check_unified-final.log`; structured results: `environment/reachable_resolution.json`, `environment/check_summary.json`.
- Rebuilt accepted modules: **0**; copied accepted Lean sources: **0**. Minimal rebuild list and source-copy provenance lists are both empty: `environment/rebuilt_modules.json`, `environment/copied_sources.json`; explanation in `REBUILDS.md`. All local Lean probes are newly authored and run without object output.

## What does not pass / inherited limitation

The optional whole-environment constant-reference scan in `dev/probe/JointReferences.lean` exits **1**, finding four absent legacy constants under `PunctureSmoothing.Microbundle.HornSpatial`:

- `retargetRepresentativeBase`
- `closedRestrictionPoint`
- `exists_closed_restriction_values`
- `closedRestrictionPoint_section`

A separate comparison, `dev/probe/BaselineReferences.lean`, run in the **unchanged original terminal environment**, exits **1** with exactly the same four missing names (`dev/probe/runs/baseline-references-001.log`). Referring declarations belong to `FormalClosedGluing`, `ClosedRepresentativePasting`, and `FormalHornGermRepresentatives`. This failure is inherited, not introduced by unification. No repair of those proof dependencies was attempted in this environment-only task. Both requested theorem axiom scans print exactly `propext`, `Classical.choice`, `Quot.sound` in `references-002.log`. These observations are not a fresh proof/kernel audit or a claim that the original Poincare theorem is complete.

The initial joint attempt failed on duplicate `ProperCoreExtension` declarations; it is preserved as `joint-001`. A broader replacement attempt passed as `joint-002`, then was narrowed to the five justified replacements above. Only **joint-003** and `check_unified-final.log` describe the final configuration. Failed inspection-helper attempts are retained; none was watchdog-killed and none produced an object.

## Reproduction

Run from `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`:

```sh
python3 capped_lean.py environment/unified.json joint dev/probe/Joint.lean
PYTHONDONTWRITEBYTECODE=1 python3 check_unified.py
```

Every Lean invocation is limited to 240 s and 8 GiB RSS by `capped_lean.py`; no killed invocation was rerun unchanged. The original preparation files `environment/environment.json`, `environment/build.py`, and `dev/probe/run.py` remain unchanged and were not used for builds; the inherited preparation environment contains external scope paths, so use the explicit unified configuration above.

This is a local environment that depends on the existing external object paths remaining available. No installation, network, sub-agent, Git mutation, toolchain change, or external file write occurred.

## SHA256 and provenance

SHA256 of every regular artifact, including this HANDOFF and the unchanged preparation templates, is in `MANIFEST.sha256.json`. That manifest also hashes the exact link text of every symlink, without following it. Existing reachable dependency `.olean` content hashes are recorded in `environment/reachable_resolution.json`. The manifest excludes itself to avoid a self-referential digest; verify with `python3 hash_artifacts.py --verify`.

Key artifact content hashes:

| Artifact | SHA256 |
|---|---|
| `environment/unified.json` | `1909c5b994cfe8cc7a02d621e29408787a6afa2a5f4f3ea6eac3aa81202b8778` |
| `dev/probe/Joint.lean` | `3c875716f086fa1133e0c2da57f4cea79a47191fa9dbf532ba1c52bfd6947b33` |
| `dev/probe/runs/joint-003.json` | `24012510e636a7eb533fa62915b064ec92ed67527e932c0dbd4bc593ae8d8511` |
| `check_unified.py` | `c4548719146c0ec9153cc28b7f968e4328cf541ba78d6c141ba945bff6abc5d4` |
| `DIAGNOSIS.md` | `f7cde1a4efb8bee63a6eb27e700ccf2cc5a76e67cba6276b2a0c0b8d62688eb3` |

No accepted source copies exist, so there are no original-source SHA256 identity checks to perform.
