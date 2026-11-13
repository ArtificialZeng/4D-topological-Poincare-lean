# LEAD-CX-UNIFY-ENV follow-up 1 handoff

Status **DONE**. Claude remains lead.

The originally affected theorem is `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds`. Its transitive constant closure reaches all three referring declarations and all four HornSpatial names. The same closure resolves every visited name in the repaired environment.

Exactly **one** module was rebuilt from a byte-identical copy of committed source. The final environment is `environment/repaired.json`. The accepted initial unification is commit `bbb43cebf`. Its earlier handoff is preserved in `build/integrity/HANDOFF-before-followup.md`.

## Results

| Check | Original unified environment | Repaired environment |
|---|---|---|
| Explicit walk of the 19 requested theorem roots | exit 1, terminal theorem has four unknown names | exit 0, every visited name resolves |
| Ideal theorem and ideal adapter | no hits or unknown names | no hits or unknown names |
| All 16 CollarEndpoint theorem declarations | no hits or unknown names | no hits or unknown names |
| collectAxioms for every requested root | standard three axioms | standard three axioms |
| Joint import file | accepted initial exit 0 | exit 0 |
| Full loaded-environment constant references | four absent names, recorded in the initial task | exit 0 across 609,351 declarations |

The 16 CollarEndpoint theorem declarations include six public theorems and ten generated proof auxiliaries. The explicit walk follows types and theorem, definition, and opaque values, with no namespace exclusions. Three positive controls also have no unresolved names after repair.

The pinned Lean implementation of `collectAxioms` uses imported cached axiom summaries and ignores unknown constants. Controls on the four absent names return empty axiom arrays in the original environment. The explicit traversal supplies the missing-name evidence.

## Object and source provenance

The three referring objects come from the Codex scopes `closed_overlap_germ_gluing/objects`, `formal_closed_pasting/objects`, and `formal_horn_assembly/build/objects`. Full physical paths, SHA256 hashes, declaration names, and dependency-path witnesses appear in `INTEGRITY.md` and `build/integrity/object-audit.json`.

The module `Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension` was rebuilt from commit `8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe`, path `stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`. This committed version appends 46 lines exposing the four public wrappers and one additional public abbreviation to the existing private primitives. The original prefix is byte-identical to the canonical source.

The copied source is `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/source/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`. Its SHA256 is `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900` and it matches both the committed blob and original accepted worktree file byte for byte. The local object is `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/objects/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean` with SHA256 `52cffbcaa173de4876dfaca0626e745617c4c8a4e3456d2cd1e2bda90302510a`. It is byte-identical to the historical wrapper object. There are no downstream rebuilds.

Source-copy identity checks are in `environment/copied_sources.json`. The ordered rebuild and object record is `environment/rebuilt_modules.json`. The one-module plan is `build/integrity/repair-plan.json`.

## Final evidence

- `dev/probe/runs/rebuild-horn-001.json` records the successful one-module build.
- `dev/probe/runs/horn-integrity-final-001.json` records the original failure.
- `dev/probe/runs/horn-integrity-repaired-final-001.json` records the repaired success using exactly the same final walk source.
- `dev/probe/runs/joint-repaired-001.json` records the repaired joint import success.
- `dev/probe/runs/references-repaired-001.json` records the complete loaded-reference scan success.
- `build/integrity/original-theorem-closures.json`, `repaired-theorem-closures.json`, and `summary.json` retain structured results and path witnesses.

The two early local helper elaborations failed on API/type errors. Two later runs were stopped for queue and module-name lookup optimizations, with changed source before restarting. An earlier repaired walk had an exit condition that classified valid watched-name hits as failures. The final helper reports those paths and fails only on unresolved names. All attempts remain archived. No watchdog limit was exceeded.

## Regeneration and use

Run `python3 setup_unified.py` to regenerate the accepted initial union, then `python3 setup_repaired.py` to regenerate the repaired overlay using the local rebuilt object. The committed source copy and exact rebuild command are recorded in `INTEGRITY.md`.

From this scope, run the final checks with the pinned binary through the watchdog.

```sh
python3 capped_lean.py environment/repaired.json horn-integrity-repaired-final "$PWD/dev/probe/HornIntegrity.lean"
python3 capped_lean.py environment/repaired.json joint-repaired "$PWD/dev/probe/Joint.lean"
```

The original `unified.json` continues to select the dependency without wrappers. Use `repaired.json` for new work importing the affected terminal dependency chain.

## Hashes

`MANIFEST.sha256.json` hashes every regular artifact, including this handoff and the copied source and rebuilt object. It also hashes the exact text of each local symlink. The manifest excludes itself. Verify with `python3 hash_artifacts.py --verify`.

| Artifact | SHA256 |
|---|---|
| `INTEGRITY.md` | `98e482a5573a25b6d7375d153b3f6cd657f20ed4c302aa3fbd120a42b0a93ccb` |
| `environment/repaired.json` | `fecc304bdfd4eacf7eb7a9e5a2dcfb0491556a9706b67bc2903f7203620f550f` |
| `dev/probe/HornIntegrity.lean` | `bef11b89d8bd403a91b7895046a4109b4189c1f9d05587946e134e97df2eccc7` |
| Rebuilt object | `52cffbcaa173de4876dfaca0626e745617c4c8a4e3456d2cd1e2bda90302510a` |

All writes and the single object build stayed inside this task scope. The run used the original pinned Lean binary and 240 second / 8 GiB RSS caps.
