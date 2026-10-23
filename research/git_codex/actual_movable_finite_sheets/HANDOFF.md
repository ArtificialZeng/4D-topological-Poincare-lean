# Movable finite fixed-sheet preparation handoff

Task: CX-ACTUAL-MOVABLE-FINITE-SHEETS  
Author: Codex relative_three_stage_next  
Recorded: 2026-10-23T06:55:35.127198+00:00  
Proof commit: `1f926d4ffb1af827de4434e946fdd65e447f5eb5`  
Worktree/branch: /Users/zeng/Lean4D-worktrees/codex-desk, agent/codex-desk.

## Actual proved consumer

Import `MovableFiniteSheetsCore`; namespace `Poincare4D.ActualMovableFiniteSheets`.
Call `movableFiniteFixedSheetsPreparationTarget_holds` on the unchanged original native
X, original d, S/C/U/A, rank/interiority/self-transversality/self-no-triples/A-clean data,
and only `forall i q, q in originalMixedCoincidences d (g i) C -> q.1 in U`.
The conclusion is ONE beta with all stated old properties, SAME RelativeReplacement
from original d on SAME U, and NativeMixedSurjectiveOn beta (g i) for every i.
There is no C subset U assumption, successful replacement or future-capture premise.
The family may be empty.

The retaining step is `movableFixedSheetRetainingTarget_holds`, import
`MovableFixedSheetRetainingCore`. Its movability is only for the new g; it retains all
old mixed conditions. `relativeReplacement_eq_outside` and
`coincidences_movable_of_relativeReplacement` supply the genuine inductive transport:
outside U the current beta equals original d, so any forbidden new coincidence would
contradict original movability. The original fixed g_i are never moved.

## Validation

Official Lean 4.35.0; Target001/RetainingCore001/Core001/Raw001/Audit001 all exit 0,
zero warnings. ALL 10 / PRIVATE 0 / GENERATED 2; two literal expanded raw types,
frozen signatures, elaborated type equality, transitive std3 and owned safety PASS.
`environment/verify.py` checked actual source/receipt/log/snapshot/object binding.
No failed Lean build occurred; no supplier was rebuilt. Existing 60e00ac7f sources
remain untouched. This is author validation, not independent semantic acceptance.

## Real boundaries and next consumer

Root owns the planned exact target-curve/protected-residual consumer feeding the
original a5afa hcross. Arbitrary compact plane-image movability does NOT automatically
supply this whole fixed sphere-image premise: K subset range q can overshoot K.
That application needs exact-range coverage or explicit whole-image movability.
No such adapter is claimed here. A-clean is not pointwise A-fixed. RelativeReplacement
only certifies a continuous homotopy and endpoint source germs, not regular homotopy,
ambient isotopy, embedded Whitney disk, DET or completion of the original theorem.

The retaining/common-ball proof and finite-induction layout reuse root's committed
60e00ac7f package. The weakened interface and actual original-to-current movability
transport are the new Codex work; exact direct source provenance is SOURCE_PINS.json.
Only the exact 33-path proof manifest was staged; this handoff is a separate file.
No foreign WIP, other worktree, history or remote was changed.
