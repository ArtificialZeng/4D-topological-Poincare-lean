# Actual finite mixed Sard choice — complete assigned target

The unchanged frozen `Poincare4D.ActualFixedSheetFiniteChoice.fixedSheetFiniteChoiceTarget` is proved by `fixedSheetFiniteChoiceTarget_holds`. Its literal expanded statement is proved by `exact_raw_fixed_sheet_finite_choice`. Target001 compiled before the freeze and all subsequent proof builds; the target stayed byte-identical to the root spec, SHA256 `8b8bf99b3b7f9ff8f326118e8e96824bdbb7f6c62f38f63009fe22d82b87763f`.

The task contract corrects the runner pin `c35efab` to dispatch `9d176f341`. The supplied spec pin is `d4f9db2cae62daa46537dac2ecd1c6da4e8944a0`; the fixed-sheet step pin is `c2c54e4d6e3143ad5d7ddaac73b3513a1f25795c`. These are coordinator-supplied provenance labels, not author-verified Git claims. No Git was used.

## Actual proof

`ProcessedMixedRegion.lean` forms the compact residual together with exactly the first k mixed cores. Compactness, the zero and full-length equations, and the successor inclusion are proved locally for the genuine `MixedSpace`.

`FiniteMixedCoordinateChoice.lean` performs finite induction on k. The parameter tail is zero, so the actual master family equals its prefix. At the next index i, the original `(data i).chart`, bump and source buffer give the permitted one-patch step; the second map g remains fixed. The right-side chart safety comes from `snd_chart_safe`, with no right bump or second perturbation.

The open gate is exactly `{w | Function.update v i w ∈ ball 0 η}`. Its openness follows from continuity of coordinate update; zero belongs because the current i-coordinate is zero. The compiled root theorem `fixedSheetRankStepTarget_holds` supplies a real Sard parameter in this gate, retaining native mixed surjectivity on all previous compact cores and R. Its self-pair compact set is empty, with vacuous surjectivity proved locally.

The new mixed conclusion is retained on `pairBuffer ∩ pairChart.source`. The supplied `pair_chart_safe` and `core_subset_buffer` put the whole new pairCore there. The actual `master_after_coordinate_update` theorem then identifies this single `patchMap` with the literal updated master family. No additive surrogate family is used. The last stage is exactly `R ∪ ⋃ i, (data i).pairCore`.

`FixedSheetFiniteChoiceMain.lean` also proves the empty-index case directly: parameter zero, `ordered_zero`, and the empty union return the original disk. No nonempty-index or successful Sard-parameter premise is introduced.

## Kernel checks and checkpoints

Official Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled all six owned modules. Per-build limits were 240 seconds and 5 GiB RSS, with 8 million wrapper heartbeats and a lower 2.4 million source limit for the induction. Peak measured RSS was 4073340928 bytes. No watchdog kill occurred. Current successful sources produce zero warnings.

`CHECKPOINT1_FINITE_MIXED_CHOICE.json` records the author-compiled full finite choice and preserves its objects separately. Work continued immediately to the authorized final checkpoint. `CHECKPOINT2_FULL_FINITE_MIXED_CHOICE.json` records the complete consumer and all-owned gate.

The final gate is `build/AuditFixedSheetFiniteChoice-001.json` and `.log`: **ALL21 PASS**, across all owned modules, including all 11 generated/internal declarations (there are no private declarations in this packet). Every owned declaration's recursive axiom closure is contained in `[propext, Classical.choice, Quot.sound]`; owned axioms, unsafe/partial declarations and implementedBy are rejected. The gate additionally verifies proof-body supplier edges through owned generated helpers: actual root Sard step, prefix and update equations, compact processed region, whole-core pair-chart inclusion, empty branch, main theorem and exact consumer.

There were seven Lean build attempts: six passed and one failed. `FiniteMixedCoordinateChoice-001` failed because `intro` bound the frozen statement's three let bindings instead of the following hypotheses. Reducing those lets before introducing the hypotheses fixed elaboration without changing the Target. Its source snapshot, full error log and receipt remain in `build/`; `-002` is the passing proof. No failed source/log was overwritten. Seven named supplier sources, matching successful source/object receipts and logs are pinned and snapshotted under `provenance/`; no supplier was rebuilt or edited.

## Exact residual DAG and handoff

There is no missing input beyond the unchanged explicit hypotheses in the assigned target. Those hypotheses include the finite `FixedSheetCoverData`, the common parameter ball with smooth/rank/future-chart invariants, and initial compact-residual mixed surjectivity. This packet does not produce those upstream inputs. The actual cover producer belongs to another author; the common-ball producer and original mixed assembly are root's parallel work. Higher self-pair invariants follow upstream from membership in that common ball; this selection theorem does not independently establish them.

Finite mixed transversality alone does not exclude triples or prove the original `ProtectedGenericDisk`, Casson or DET. These claims remain open outside this packet. See `REMAINING_DAG.json` for the explicit boundary.

`RECEIPT.json`, `MANIFEST.json`, `HOST_COMMIT_FILES.json` and `BUILD_ACCOUNTING.json` bind the exact sources, immutable target freeze, compiler, environment, wrapper snapshots, successful builds, all preserved failures and gate. `environment/verify_delivery.py` checks and seals the packet. Object directories are local rebuild artifacts and excluded from the host commit list. The coordinator owns the commit; the author made no Git calls, model dispatches, foreign writes, predecessor edits, dependency rebuilds, push or network/account/billing changes.
