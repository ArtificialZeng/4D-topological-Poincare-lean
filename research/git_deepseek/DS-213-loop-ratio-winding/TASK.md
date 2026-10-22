# DS-213-LOOP-RATIO-WINDING — exact literal quotient consumer

ONLY work in `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-213-loop-ratio-winding/`. This is preparation for one bounded DeepSeek call; root alone registers/starts it. No model launch, Git, foreign writes, account/API changes, or public push. Preserve all historical tasks, existing WIP, attempt receipts and limits.

## Actual mathematical target

`LoopRatioTarget.lean` is already officially4.35 compiled Target001/std3/zero warnings and frozen before Core. It defines the genuine continuous nonzero loop `loopQuotient c' c` by pointwise complex division NEW/OLD, retaining the existing original chosen-lift `integerWinding`. It fixes all five clauses: literal value formula; winding quotient = winding new minus winding old; equal loops' quotient = literal constant1; nonzero constant loops' winding0; pointwise equal new/old implies quotient value1. Do not redefine winding or add a successful division/winding hypothesis.

Author ONLY `LoopRatioCore.lean`, `REPORT.md`, `HANDOFF.json`. Main exact name `Poincare4D.ActualLoopRatioWinding.loopRatioWindingTarget_holds : loopRatioWindingTarget`. Main must import the immutable target. Other Lean/harness files are frozen; do not edit them.

## Minimal real route, no covering-lift duplication

1. Import/reuse `ActualWindingTwistAdditivity.integerWinding_loopProduct` from exact LoopMultiplication supplier. Prove the ACTUAL continuous-map equality `loopProduct (loopQuotient c' c) c = c'` by ContinuousMap.ext, Subtype.ext and `div_mul_cancel₀ _ (c u).property`. Pointwise complex division is the actual target definition.
2. Apply existing product winding theorem to those exact two loops and the equality, then integer subtraction arithmetic gives the desired winding difference. No inverse-loop construction or new realArgument lift is needed.
3. Equal-loop quotient and pointwise1 follow `div_self (c u).property`, actual value extensionality. REUSE `ActualFramingCoordinateNaturality.integerWinding_const` for the already-proved constant-loop clause, do not redo it.
4. All returned names/functions and raw five clauses stay literal; convenience lemmas in YOUR Core are allowed and ALL will be audited.

## Actual consumer

Frozen `LoopRatioConsumers.lean` expands the complete five-clause raw statement. Its second theorem takes the actual new/old loops and a source-boundary subset E with real EqOn values, proving ratio=1 there AND the integer winding difference. Root's separate whole-boundary Euler chain needs this exact literal ratio to isolate the genuinely changed boundary segment. This algebra DOES NOT prove the original geometric coordinate identification, prescribed section comparison, relative Euler excision or global framing. Do not claim any of those from winding algebra.

## Execution and acceptance

Run sequentially from this directory:

`python3 build.py LoopRatioCore`
`python3 build.py LoopRatioConsumers`
`python3 build.py AuditLoopRatio`
`python3 finalize.py`

Target001 is already compiled; compile it again only if genuinely necessary, never modify it. Frozen official wrapper enforces240s/5GiB per compiler, actual source/environment/object/log snapshots and preserved failures. Core/consumer/gate must actually pass with no sorry/admit/sorryAx/owned axiom/unsafe/partial/implementedBy. Audit enumerates ALL new private/generated declarations by module origin and enforces std3 and exact raw main/expanded types. No dependency-bank build or hash sweep. Existing pinned source/object/receipt triples provide all required APIs.

Write honest REPORT and JSON HANDOFF before finalize. `finalize.py` validates frozen harness and source-bound evidence and produces FINAL_VERIFICATION/READY_FOR_COMMIT with at most64files; preserve failed attempts and stop with a specific report if that cap is exceeded rather than deleting records. Root runs bounded20min40steps with the existing provider/account/Engine; no unchanged retry loops and no worker Git. Return the actual declaration, successful receipts and manifest, not a fabricated commit SHA. No successor beyond this task.
