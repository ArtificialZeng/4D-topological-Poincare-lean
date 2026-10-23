# Freeze — CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

Defined literally, as in the contract:
- `newOpenMarks T n := {a : NewMarks T n | ‖(a.2.2 : Plane)‖ < normalRadius}`;
- `oldPositiveCut T n := positiveBoundary T n \ nextAttach T n '' newOpenMarks T n`.

`stagePositiveSuccessorTarget` states, for every original `T`, `n`, all clauses together:
1. the old preimage, `stageMap ⁻¹' positiveBoundary (n+1) = oldPositiveCut n`;
2. each new top block's preimage, equal to the original single-block `ActualReembeddingContract.positiveBoundary`;
3. the exact cover;
4. `IsClosed (oldPositiveCut)` and a closed restricted embedding into `positiveBoundary (n+1)`, and the same for
   every child's block positive boundary.

`positiveBoundary` is root's frozen `ActualFiniteStageMappingCylinder.positiveBoundary` (`81ac6b6de`/`1f97ff261`);
`nextAttach` and `NewMarks` are root's `ActualStageSuccessorAdjunction` (`1ad4c5ef`). No new premise. The raw
consumer is `exactRaw`.
