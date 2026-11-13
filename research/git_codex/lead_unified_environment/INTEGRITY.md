# HornSpatial object integrity

Follow-up 1 is DONE. The original terminal theorem reaches all four missing names. One committed-source module rebuild repairs its complete constant closure. The final repaired audit exits 0 for all 19 requested theorem roots.

## Referring object files

Object metadata was read directly by `dev/probe/HornObjectAudit.lean` under the pinned Lean and watchdog. The audit exits 0. Paths below identify physical files. Full hashes and references are recorded in `build/integrity/object-audit.json`.

### `ClosedRepresentativePasting.olean`

Object directory `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_closed_pasting/objects`.

SHA256 `a0ef0d6ff0b790e763004998b967b021984254284c00ecba2d77689163c2c0ec`.

Referring declaration `PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives`.

- `PunctureSmoothing.Microbundle.HornSpatial.retargetRepresentativeBase`
- `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint`
- `PunctureSmoothing.Microbundle.HornSpatial.exists_closed_restriction_values`
- `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint_section`

### `FormalClosedGluing.olean`

Object directory `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/closed_overlap_germ_gluing/objects`.

SHA256 `d241b394760db5c7173e75e4e0429c32124154ed836c9c7af4cfef816151b635`.

Referring declaration `LashofFormalClosedGluing.exists_unique_union_germ`.

- `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint`

### `FormalHornGermRepresentatives.olean`

Object directory `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_horn_assembly/build/objects`.

SHA256 `1fda60ae463df4b1eac3ec73d42541ff2a0c616aa95debd48027c586166aa421`.

Referring declaration `LashofFormalHornGermRepresentatives.exists_representative_horn_of_double_faces`.

- `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint`

## Defining dependency versions

The module is `Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension`, with namespace `PunctureSmoothing.Microbundle.HornSpatial`.

- Object `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean`. SHA256 `86e5151110347d6494442f9167aad0d3412b79b16c374a4cdd7b38eaeae12f30`. Defines 0 of the four missing names.
- Object `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_closed_pasting/objects/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean`. SHA256 `52cffbcaa173de4876dfaca0626e745617c4c8a4e3456d2cd1e2bda90302510a`. Defines 4 of the four missing names.

Both versions were found by inspecting the original families’ object directories. The canonical version selected by `unified.json` has zero of the four names. The `formal_closed_pasting/objects` version defines all four. Its public wrappers expose the existing private `restrictionPoint`, `restrictionPoint_section`, `retargetBase`, and `exists_closed_piece_values` results.

The wrappers are committed in `8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe`, path `stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`, Git blob `c0a55930483a7e1ddebe4b22fe55ed4ee2a28cf2`, source SHA256 `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900`. The parent blob is `459a1dcca30878b4240421f5c640f7542149b329` and has SHA256 `7b3e4173f32f354ea78ffec642053bae24db2d7a2c17e96c0c1883da028f28a0`. The committed source is exactly the parent file plus 46 appended lines. The patch and Git searches are retained in `build/integrity/horn-api-addition.patch`, `git-search.log`, and `wrapper-commit.log`.

The full-repository `git log --all -SclosedRestrictionPoint --oneline -- '*.lean'` finds the API-addition commits `8a0c2ee64` and `2d7ba6eb3`, plus downstream use commits `9f27734fd`, `e61e78747`, `48e4c5e7d`. A path-limited search of the canonical repository finds the same two API-addition commits.

## Constant-closure check

The pinned Lean 4.35.0 `Lean/Util/CollectAxioms.lean` uses cached axiom summaries for imported declarations. Its unknown-constant branch is `none => pure ()`. Consequently collectAxioms alone can return the standard three axioms despite these missing names. The explicit walk checks every visited name against the loaded environment and follows constant types and theorem, definition, and opaque values, including generated auxiliaries.

The historical successful build receipt is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_closed_pasting/build/run-002.json`. Its source SHA256 is `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900`, exactly matching the committed wrapper source. The current file at `/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean` also has that hash. The canonical source at the original preservation root has the parent-source hash `7b3e4173f32f354ea78ffec642053bae24db2d7a2c17e96c0c1883da028f28a0`.

## Requested theorem results in unified.json

The completed explicit traversal is `dev/probe/runs/horn-integrity-final-001.log`, with receipt `horn-integrity-final-001.json`. It exits 1 because one requested theorem reaches unknown constants. It checks 19 roots, comprising the three individually named theorems and all 16 theorem declarations owned by `CollarEndpoint`, including ten generated proof auxiliaries. Every root reports `collectAxioms = [propext, Classical.choice, Quot.sound]`.

| Theorem | Constants visited | Referring/missing hits | Unknown names |
|---|---|---|---|
| `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds` | 91925 | 7 | 4 |
| `Poincare4D.IdealHandleModel.idealTheorem81_holds` | 39406 | 0 | 0 |
| `Poincare4D.IdealAdapter.actualIdealRootComparison_holds` | 87582 | 0 | 0 |
| `Poincare4D.CollarEndpoint.ofAlignedApproximants._proof_1` | 42428 | 0 | 0 |
| `Poincare4D.CollarEndpoint.ofCommonQuotient_formula` | 42441 | 0 | 0 |
| `Poincare4D.CollarEndpoint.compactCollarInWindow._proof_2` | 42423 | 0 | 0 |
| `Poincare4D.CollarEndpoint.chooseAlignedApproximants._proof_2` | 42421 | 0 | 0 |
| `Poincare4D.CollarEndpoint.chooseAlignedApproximants._proof_3` | 42422 | 0 | 0 |
| `Poincare4D.CollarEndpoint.restrictToWindow._proof_1` | 42430 | 0 | 0 |
| `Poincare4D.CollarEndpoint.full_extension_on_window` | 42428 | 0 | 0 |
| `Poincare4D.CollarEndpoint.normalizeOnWindow._proof_1` | 42427 | 0 | 0 |
| `Poincare4D.CollarEndpoint.normalizeByExtension._proof_1` | 42417 | 0 | 0 |
| `Poincare4D.CollarEndpoint.window_normalization_iff` | 42436 | 0 | 0 |
| `Poincare4D.CollarEndpoint.normalization_iff` | 42426 | 0 | 0 |
| `Poincare4D.CollarEndpoint.commonQuotientConsumerStatement_holds` | 42441 | 0 | 0 |
| `Poincare4D.CollarEndpoint.chooseAlignedApproximants._proof_4` | 42422 | 0 | 0 |
| `Poincare4D.CollarEndpoint.compactCollarInWindow._proof_1` | 42416 | 0 | 0 |
| `Poincare4D.CollarEndpoint.chooseAlignedApproximants._proof_1` | 42421 | 0 | 0 |
| `Poincare4D.CollarEndpoint.window_compact_equation` | 42441 | 0 | 0 |

### Exact terminal dependency paths

```text
Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
  -> Poincare4D.TopChainTerminal.terminal_of_ownProduct
  -> Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  -> Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing
  -> LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
  -> LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages_of_exhaustion
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages
  -> LashofInfiniteAnnularStages.constructedLink
  -> LashofInfiniteAnnularStages.chosenSuccessor
  -> LashofInfiniteAnnularStages.nonempty_actualSuccessor
  -> LashofFiniteAnnularStageIteration.exists_next_exhaustion_stage
  -> LashofFiniteAnnularStageIteration.exists_finite_annular_iteration
  -> LashofFiniteAnnularStageIteration.exists_batch_step
  -> LashofAnnularRepresentativeStageStep.exists_annular_representative_stage_step
  -> DS059CrossBatchHoles.generated_annular_batch_spec
  -> LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
  -> LashofActualPerforatedCompactExtension.exists_buffered_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_finite_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_closed_union_interval_representatives
  -> LashofFormalClosedGluing.exists_unique_union_germ
```

```text
Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
  -> Poincare4D.TopChainTerminal.terminal_of_ownProduct
  -> Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  -> Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing
  -> LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
  -> LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages_of_exhaustion
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages
  -> LashofInfiniteAnnularStages.constructedLink
  -> LashofInfiniteAnnularStages.chosenSuccessor
  -> LashofInfiniteAnnularStages.nonempty_actualSuccessor
  -> LashofFiniteAnnularStageIteration.exists_next_exhaustion_stage
  -> LashofFiniteAnnularStageIteration.exists_finite_annular_iteration
  -> LashofFiniteAnnularStageIteration.exists_batch_step
  -> LashofAnnularRepresentativeStageStep.exists_annular_representative_stage_step
  -> DS059CrossBatchHoles.generated_annular_batch_spec
  -> LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
  -> LashofActualPerforatedCompactExtension.exists_buffered_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_finite_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_closed_union_interval_representatives
  -> LashofFormalClosedGluing.exists_unique_union_germ
  -> PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint
```

```text
Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
  -> Poincare4D.TopChainTerminal.terminal_of_ownProduct
  -> Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  -> Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing
  -> LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
  -> LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages_of_exhaustion
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages
  -> LashofInfiniteAnnularStages.constructedLink
  -> LashofInfiniteAnnularStages.chosenSuccessor
  -> LashofInfiniteAnnularStages.nonempty_actualSuccessor
  -> LashofFiniteAnnularStageIteration.exists_next_exhaustion_stage
  -> LashofFiniteAnnularStageIteration.exists_finite_annular_iteration
  -> LashofFiniteAnnularStageIteration.exists_batch_step
  -> LashofAnnularRepresentativeStageStep.exists_annular_representative_stage_step
  -> DS059CrossBatchHoles.generated_annular_batch_spec
  -> LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
  -> LashofActualPerforatedCompactExtension.exists_buffered_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_finite_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_closed_union_interval_representatives
  -> LashofFormalClosedGluing.exists_unique_union_germ
  -> PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives
```

```text
Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
  -> Poincare4D.TopChainTerminal.terminal_of_ownProduct
  -> Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  -> Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing
  -> LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
  -> LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages_of_exhaustion
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages
  -> LashofInfiniteAnnularStages.constructedLink
  -> LashofInfiniteAnnularStages.chosenSuccessor
  -> LashofInfiniteAnnularStages.nonempty_actualSuccessor
  -> LashofFiniteAnnularStageIteration.exists_next_exhaustion_stage
  -> LashofFiniteAnnularStageIteration.exists_finite_annular_iteration
  -> LashofFiniteAnnularStageIteration.exists_batch_step
  -> LashofAnnularRepresentativeStageStep.exists_annular_representative_stage_step
  -> DS059CrossBatchHoles.generated_annular_batch_spec
  -> LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
  -> LashofActualPerforatedCompactExtension.exists_buffered_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_finite_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_closed_union_interval_representatives
  -> LashofFormalClosedGluing.exists_unique_union_germ
  -> PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives
  -> PunctureSmoothing.Microbundle.HornSpatial.retargetRepresentativeBase
```

```text
Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
  -> Poincare4D.TopChainTerminal.terminal_of_ownProduct
  -> Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  -> Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing
  -> LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
  -> LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages_of_exhaustion
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages
  -> LashofInfiniteAnnularStages.constructedLink
  -> LashofInfiniteAnnularStages.chosenSuccessor
  -> LashofInfiniteAnnularStages.nonempty_actualSuccessor
  -> LashofFiniteAnnularStageIteration.exists_next_exhaustion_stage
  -> LashofFiniteAnnularStageIteration.exists_finite_annular_iteration
  -> LashofFiniteAnnularStageIteration.exists_batch_step
  -> LashofAnnularRepresentativeStageStep.exists_annular_representative_stage_step
  -> DS059CrossBatchHoles.generated_annular_batch_spec
  -> LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
  -> LashofActualPerforatedCompactExtension.exists_buffered_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_finite_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_closed_union_interval_representatives
  -> LashofFormalClosedGluing.exists_unique_union_germ
  -> PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives
  -> PunctureSmoothing.Microbundle.HornSpatial.exists_closed_restriction_values
```

```text
Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
  -> Poincare4D.TopChainTerminal.terminal_of_ownProduct
  -> Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  -> Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing
  -> LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
  -> LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages_of_exhaustion
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages
  -> LashofInfiniteAnnularStages.constructedLink
  -> LashofInfiniteAnnularStages.chosenSuccessor
  -> LashofInfiniteAnnularStages.nonempty_actualSuccessor
  -> LashofFiniteAnnularStageIteration.exists_next_exhaustion_stage
  -> LashofFiniteAnnularStageIteration.exists_finite_annular_iteration
  -> LashofFiniteAnnularStageIteration.exists_batch_step
  -> LashofAnnularRepresentativeStageStep.exists_annular_representative_stage_step
  -> DS059CrossBatchHoles.generated_annular_batch_spec
  -> LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
  -> LashofActualPerforatedCompactExtension.exists_buffered_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_finite_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_closed_union_interval_representatives
  -> LashofFormalClosedGluing.exists_unique_union_germ
  -> PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives
  -> PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint_section
```

```text
Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
  -> Poincare4D.TopChainTerminal.terminal_of_ownProduct
  -> Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  -> Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing
  -> LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
  -> LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages_of_exhaustion
  -> LashofInfiniteAnnularStages.exists_actual_infinite_annular_stages
  -> LashofInfiniteAnnularStages.constructedLink
  -> LashofInfiniteAnnularStages.chosenSuccessor
  -> LashofInfiniteAnnularStages.nonempty_actualSuccessor
  -> LashofFiniteAnnularStageIteration.exists_next_exhaustion_stage
  -> LashofFiniteAnnularStageIteration.exists_finite_annular_iteration
  -> LashofFiniteAnnularStageIteration.exists_batch_step
  -> LashofAnnularRepresentativeStageStep.exists_annular_representative_stage_step
  -> DS059CrossBatchHoles.generated_annular_batch_spec
  -> LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension
  -> LashofActualPerforatedCompactExtension.exists_buffered_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives
  -> LashofFiniteOriginalShellAssembly.exists_finite_shell_adjoining
  -> LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
  -> LashofOriginalShellComparison.exists_topcell_comparison_whole_cell_formal_input
  -> LashofOriginalShellComparison.exists_comparison_of_whole_cell_isotopy
  -> LashofFormalGermSSet.formal_restriction_fibration
  -> LashofFormalHornGermRepresentatives.exists_horn_germ_of_double_faces
  -> LashofFormalHornGermRepresentatives.exists_representative_horn_of_double_faces
```

The traversal uses the loaded private view of the environment. Each visited declaration contributes references from its type and its theorem, definition, or opaque value. Generated auxiliaries are followed by name, with no namespace exclusions. A visited absent name is an explicit failure. Positive controls for each referring declaration reach the missing names. Controls on the four absent names show that the pinned collectAxioms returns an empty array for each, confirming its unknown-name behavior.

## Repair plan

Rebuild exactly one module, in this dependency order.

1. `Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension` from commit `8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe`, file `stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`, source SHA256 `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900`.

The committed source appends the existing public wrapper definitions to the canonical source. The preceding source bytes and module name are identical. The three referring objects require those wrapper declarations. All other imports keep the accepted union selections. The local repaired union selects the rebuilt object and supplies the complete package tree. The full requested theorem walk has been repeated there. Rebuild count is one.

## Completed repair

**One module rebuilt successfully.** The rebuilt module is `Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension`.

Copied committed source `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/source/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean` has SHA256 `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900` and is byte-identical to both the committed blob and the accepted worktree file.

Output object `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/objects/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean` has SHA256 `52cffbcaa173de4876dfaca0626e745617c4c8a4e3456d2cd1e2bda90302510a`. It is byte-identical to the historical wrapper object found during diagnosis.

The build exits 0 with receipt `dev/probe/runs/rebuild-horn-001.json`. The original source prefix remains byte-identical because this committed version adds the 46 public-wrapper lines at the end. Every other accepted object is reused. The minimal ordered rebuild list is in `build/integrity/repair-plan.json`; source and object manifests are `environment/copied_sources.json` and `environment/rebuilt_modules.json`.

The repaired environment is `environment/repaired.json`. `setup_repaired.py` regenerates `repaired_union/`, a complete overlay of the original union with the rebuilt HornRepresentativeExtension object. The old HornRepresentativeExtension editor metadata is omitted.

### Repeated requested theorem checks

The same final `HornIntegrity.lean` source, SHA256 `bef11b89d8bd403a91b7895046a4109b4189c1f9d05587946e134e97df2eccc7`, was run in both environments.

| Environment | Exit | Requested roots | Roots with unknown constants |
|---|---|---|---|
| `environment/unified.json` | 1 | 19 | 1 |
| `environment/repaired.json` | 0 | 19 | 0 |

The sole originally affected theorem is `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds`. Its transitive closure has 91,925 constant names in each run. The repaired run resolves all four names and every other visited name. The three referring declarations remain in its dependency paths. Each of the other 18 requested roots has zero referring-name hits and zero unknown names in both runs. The three positive-control walks also have zero unknown names after repair. Every requested theorem reports the same three standard axioms in both environments.

Final raw receipts are `dev/probe/runs/horn-integrity-final-001.json` and `dev/probe/runs/horn-integrity-repaired-final-001.json`. Structured records and path witnesses are in `build/integrity/original-theorem-closures.json`, `build/integrity/repaired-theorem-closures.json`, and `build/integrity/summary.json`.

`Joint.lean` also exits 0 in the repaired environment, with receipt `dev/probe/runs/joint-repaired-001.json`.

### Reproduction

Run from this task scope.

```sh
python3 setup_unified.py
python3 capped_lean.py environment/unified.json rebuild-horn --root="$PWD/source/integrity" "$PWD/source/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean" -o "$PWD/objects/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean"
python3 setup_repaired.py
python3 capped_lean.py environment/repaired.json horn-integrity-repaired-final "$PWD/dev/probe/HornIntegrity.lean"
python3 capped_lean.py environment/repaired.json joint-repaired "$PWD/dev/probe/Joint.lean"
```

The committed source copy is already staged in the scope. Object output directories were created locally before the build. Every Lean invocation uses `capped_lean.py`, the original pinned binary, 240 seconds, and 8 GiB RSS.

### Inspection attempt history

Two initial helper elaborations failed on local API/type errors. Two subsequent helper runs were deliberately terminated to optimize the dependency queue and cache the computed module-name array. The source changed before each restart. The first repaired walk reported defined watched names as an error because of its original exit condition. The final helper retains those hit reports and fails only when a requested closure has an unresolved name. The final runs above use the same corrected source. All attempts and receipts are retained.

### Full loaded-environment reference check

`JointReferences.lean` exits 0 in `environment/repaired.json`, with receipt `dev/probe/runs/references-repaired-001.json`. It prints `REFERENCE_CLOSURE_PASS constants=609351`, after checking references from every loaded declaration type and value. Both originally requested theorem axiom scans print `propext`, `Classical.choice`, and `Quot.sound`.

The original `environment/unified.json` still resolves the canonical object without the four wrappers. New work using the three referring modules requires `environment/repaired.json`. The repaired full-environment scan finds no remaining unresolved constant references.
