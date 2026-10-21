# Original DS196 q-flow ODE — author recovery result

**AUTHOR COMPILED: all THREE ORIGINAL clauses closed.** Human review: **NOT_REVIEWED**. Original Freedman4D goal: **NOT_COMPLETE**. This is an author package following ownership transfer, not a referee report.

## Original specification is unchanged

The specification is the actual already compiled DeepSeek `DS-196-native-qchart-flow-ode/source/NativeQChartFlowODETarget.lean`, SHA256 `7597c45f46fbcb5c2268400928902a27da370473401a06f83571092a55d58818`. Its actual Target-002 pass receipt and object hash were verified before reuse; see `environment/ORIGINAL_TARGET_PIN.json`. No replacement target was written.

The new theorem `NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds` proves that ORIGINAL `NativeQChartFlowODETargets.nativeQChartFlowODETarget` directly. It retains original W=`CappedCylinder (U : Set P)` and actual fiveModel, original D/F, memberships, smooth g, positive epsilon, original chart/radius inequalities and gap, SAME supplied canonical full C, and literally the original canonical k.

Its sole dynamical input is an arbitrary actual `Phi : Flow Real W` whose curves are `IsMIntegralCurve` for this SAME k.field. At every time s where the actual point is in the original q model-ball image `N(y)^2 < 3 epsilon`, write `y(t)=chi_q.symm(Phi t x)`. The outputs are ALL three original clauses:

1. Actual chart derivative `y' = qCancellationModel k y`.
2. Actual positive-coordinate squared-norm derivative `2*qPositiveRate k y*norm(posPart y)^2`.
3. Actual axial-coordinate derivative `qAxialRate k y`.

Axes and origin are retained. No Good, Boundaryless, nonaxis, norm-nonzero, desired ODE/formula, qZ, old-flow stay, coefficient sign or escape premise was added.

## Proof and necessary suppliers

The coordinate clause calls root's genuine same-S q bridge at commit `312630139cfbf80de895979019ccf86364ded5ec`. It does not redo general curve uniqueness, manufacture a new flow, or substitute old F for Phi.

`canonical_qChartZ` calls the complete original raw qZ producer `QChartZFormula.nativeQChartZTarget_proof`; it does NOT call its generic version requiring a chart-stay premise. The regular-domain and reference-level inputs are internally supplied by the same canonical middle record, normalized through original cone gamma/nu identities. This raw-to-canonical normalization follows the existing DS190 source pattern (its qZ-supplier block). The q index is retained literally in all projections, coordinates and models.

`posPart_velocity` derives the pointwise positive projection of the literal original qCancellationModel. Inside its ACTUAL oriented tube it applies the full raw qZ formula, then the actual model and q-perturbation projection identities, yielding exactly DS189's existing qPositiveCoefficient definition. Outside the tube the middle modification is absent and the projection is `-theta • posPart`. No coefficient nonzero/sign theorem or nonaxis hypothesis is needed for this identity.

`uq_velocity` derives the pointwise axial projection by the existing additive/scalar uq identities and original `uq_modelField`. Inside the tube it projects the NEGATIVE part of the full same qZ formula, retaining its literal minus sign, kappa, positive-norm-square numerator and total-norm-square denominator. Outside the tube it is the old model plus actual q-push, precisely as the original qAxialRate definition states. No denominator-nonzero assumption or axis exclusion is used.

The terminal theorem obtains actual q-ball membership of y(s) from the original chart witness. It composes the coordinate derivative with the existing continuous linear posPart projection and differentiates the genuine squared norm; this is valid at zero. It composes with the continuous linear negative-coordinate projection to obtain uq's derivative. The two pointwise identities then give the two ORIGINAL scalar rates. No scalar derivative is postulated.

## Failed old main is excluded

Only the compiled ORIGINAL Target is exposed through `target_dependency_objects`. This contains links for `NativeQChartFlowODETarget` only. The failed DeepSeek `NativeQChartFlowODE` main is not in the configured LEAN_PATH and is never imported. The new gate explicitly rejects that module in the imported environment and verifies that the original target declaration comes from the original Target module. All prior DeepSeek failures and drafts remain untouched; new failed attempts and their receipts are also preserved.

## Actual checks

- `NativeQChartFlowODERecovery-004`: official Lean 4.35 rc0, no errors/warnings; final theorem axioms are exactly standard three.
- `AuditQChartFlowODERecovery-001`: official Lean 4.35 rc0, ALL **20** declarations owned by the new mathematical module, including private/generated equation/congruence declarations, pass std3 and safety. No owned axiom, unsafe, partial or implementedBy declaration; no sorryAx dependency.
- The separately written exact ORIGINAL raw consumer reproduces all three original clauses and passes std3/safety. Its full printed type is in the audit log.

Every actual new attempt retains source-before/after hashes, an actual pre-execution source snapshot, actual command/cwd/start/finish/return code, log, environment and successful object hashes. There was no old-bank or dependency rebuild. New failed attempts were namespace/normalization/local-name bookkeeping; none is a pass receipt.

## New source bindings

- `AuditQChartFlowODERecovery.lean`: `c6cd59357bc8b452e75e3e0fd86ea8a48e5437a9f0d466bff686e9806b07029b`
- `NativeQChartFlowODERecovery.lean`: `56f43d358fdffb42adae3d9e25a1fae25ac0c2b3817495c8db828b4f06e6fb20`

## Scope boundary

This closes the original DS196 local q-coordinate three-derivative producer. It proves no strict coefficient sign, monotonicity, q-ball finite exit, p entrance, whole-strip escape, new Good package, cancellation, product, DET/Whitney or original theorem. Frozen q/field/flow/middle/p proofs and peers' active sources were not edited. No Git, shared state, UI or extra model calls were used; root handles commit/registration.
