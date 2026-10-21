# DS196 — SAME new cancellation flow: actual q-chart differential equations

WORKING DIRECTORY FIRST: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-196-native-qchart-flow-ode`
MATH SOURCE TO WRITE EARLY: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-196-native-qchart-flow-ode/source/NativeQChartFlowODE.lean`
FROZEN EXACT TARGET: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-196-native-qchart-flow-ode/source/NativeQChartFlowODETarget.lean`
OFFICIAL BUILD: `python3 environment/build.py NativeQChartFlowODE`
STRICT OWNED AUDIT RUNNER AFTER MAIN: `python3 environment/run_audit.py`

OPEN actual proof assignment, root-approved exact SAME-new-Phi three-derivative shape. Root owns launch/queue/Git/state. Do not call a model, UI, state/Git tools or compile old banks. Only own main source plus eventual frozen Audit; helpers stay in main. Write actual math within the first five author tool calls. No new API-census/devProbe modules. Preserve every actual attempt/snapshot/log; no pretending the target is proved before main and strict audit pass.

Prove the SINGLE public terminal:
Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODETargets.nativeQChartFlowODETarget_proof
  : NativeQChartFlowODETargets.nativeQChartFlowODETarget

## Exact semantics — read the frozen target

Fix the original actual physical-boundary capped W, same g/D/F/hp/hq/hg, epsilon>0, raw r0²<2epsilon and 8epsilon<rm² bounds, gp+2epsilon<gq, and SAME C:CanonicalFullCancelConsts. Let k:=the ACTUAL canonicalFieldParameters D F hp hq hg hε hchart hlt C, S:=k.field. C fixes the same numeric constants, cutoffs, q-push and middle field; do not choose another C/K/S.

Phi:Flow ℝ W and (forall z, IsMIntegralCurve(fun t=>Phi t z) k.field) are the ONLY dynamical input. This is already produced for this SAME k by NativeCancelFlowLaws.exists_canonical_field_flow. It is not a desired coordinate ODE/escape/stay certificate. Do not replace Phi by the OLD F.flow, whose vector field is D.V. That would be a different dynamics.

For EVERY x,s with the single actual membership Phi s x in chi_q '' {y | N(y)²<3epsilon}, let y(t)=chi_q.symm(Phi t x). Prove all THREE exact local HasDerivAt clauses:

1. y'(s) = qCancellationModel k (y s), the literal already-proved k.field q-pullback model.
2. derivative of norm(posPart(y(t)))² at s is 2*qPositiveRate k (y s)*norm(posPart(y s))². qPositiveRate uses the EXISTING DS189 qPositiveCoefficient k.middle y INSIDE the actual orientedTube and -theta outside it.
3. derivative of actual uq(y(t)) at s is qAxialRate k (y s), the literal expanded original model + actual qModel push + actual CP3 negative-qZ-part expression in the target.

The target keeps the original k/S/Phi and actual chart/dimension. It includes the origin, both q-arm signs and posPart=0; do not add nonaxis/nonzero-coordinate/orientation/whole-interval-stay premises. The rate's if handles actual tube membership. The one q-ball membership supplies the chart-domain witness locally by the already proved normal-chart radius bounds.

Good fields needed: NONE. There is no Good, Boundaryless assumption or desired ODE/escape/old-F hstay/qZ certificate in the target. Do not add one. C is the already produced actual FULL constants because that is the exact field k; no additional successful Good data are used.

## Genuine consumer and non-overlap

Reference CancelFlow.lean:422–437 proves the new cancellationField q-chart coordinate derivative. Its direct companion CancelFlowQ.lean:857–868 derives norm(posPart)² and uq derivatives along the actual cancellationFlow. They feed qRegion escape at1063–1091, which only LATER uses Good. The present local derivative interface is absent from existing native NEW-flow suppliers: NativeCancelFlowLaws gives SAME S global flow/integral/smoothness/end invariance, but not these q-chart equations.

Do not redo old F q-deformation, its CP1 stay argument, CP2 positive scaling, CP3 qZ/product ODE, DS189 coefficient proof, global field/nonzero, generic completeness or generic flow construction. Claude owns all Good numerics/shrink/carrier-inclusion; another agent owns new other-arm flow comparison/escape. This scope is ONLY the SAME new Phi q-chart local differential equations. NO escape, norm monotonicity, coefficient negativity or Good production.

In particular DS189's public coefficient statement is NONZERO, not NEGATIVE. Never infer norm decrease from it. The target only uses its existing coefficient DEFINITION and the actual qZ formula. No new coefficient inequality is needed, and none is requested.

## Minimal actual proof route

A. Actual chart derivative for SAME S/Phi. From the q-ball image witness z with N(z)²<3epsilon, k.norm_lt_rm_of_sq_lt_three_epsilon (Lean spelling norm_lt_rm_of_sq_lt_three_ε) gives N(z)<rmq<Rq'. Hence Phi s x is genuinely in the actual normal-chart image ball. Use its chart inverse left/right identities to identify z=y(s).
Instantiate the existing manifold chain rule HasMFDerivAt.comp with (hPhi x s) and (D.chart q hq).mdifferentiableAt_symm at that actual chart-domain witness, then the standard hasMFDerivAt_iff_hasFDerivAt / hasDerivAt_iff_hasFDerivAt bridges. Apply the EXISTING k.pullback_field_q_of_sq_lt at y(s). This proves the literal qCancellationModel derivative.
Do not reimplement a general chain-rule library or add Boundaryless. NativeFlowChartCalculus.lean:44–64 is an already-working fiveModel INSTANCE pattern; its public theorem is specific to OLD F/D.V and cannot itself be applied to new k.field. Specialize the existing generic HasMFDerivAt.comp API to the actual hPhi here.

B. Pointwise coordinate rates from EXISTING algebra. On N(y)²<3epsilon, prove posPart(qCancellationModel k y)=qPositiveRate k y • posPart y and uq(qCancellationModel k y)=qAxialRate k y. Split ONLY the actual chi_q y in orientedTube condition.
- Outside it the middle term is literally absent; use existing ModelField.posPart_modelField, CancelModel.posPart_qPerturbationField, uq_add/uq_smul/uq_modelField and the actual k.qModel definition. Do not alter k.field.
- Inside it use the ALREADY PROVED QChartZFormula.nativeQChartZTarget_proof, with the original raw inputs and canonical c2/nu/lo/hi and regular/strip data obtained from C.middleParameters/DS184. Select its full qChartZ expression; it INTERNALLY produces CP1 stay/CP2 scaling and needs no new stay certificate. Do not reprove those.
- k.qChartZ y is definitionally NativeQChartZTargets.qChartZ F hq k.middle.c2 k.middle.nu y. The negative part is (-kappa)*(posNorm²/(negNorm²+posNorm²)) • negPart y; the positive part has negNorm² in the numerator. These are exactly the target's two rates.
- Reuse existing ModelField.posPart_add/smul/neg/recombine, CancelModel.uq_add/smul and uq_apply (or continuous linear projection), and CancelModel.posPart_qPerturbationField. The actual q push's axial term deliberately remains uq(k.qModel y), which has the existing public uq_qPerturbationField formula if a single rewrite is convenient. No new coefficient nonzero/sign proof.
- Read-only guidance: DS190 NativeQNonaxisField.lean:74–117 already has the correct SAME canonical raw specialization of the public full qZ producer; that hqZ_formula is proof-local, so reuse its specialization pattern, not a fabricated public theorem. Its later hcoef=0 argument is not this task and must not be repeated.

C. Compose the actual HasDerivAt from A with the EXISTING ModelField.posPartL continuous linear map and .norm_sq. Rewrite the pointwise equality from B and inner_smul_right/real_inner_self_eq_norm_sq to obtain the literal scalar rate.
For uq use the existing one-dimensional continuous linear projection (EuclideanSpace.proj at0 composed with ModelField.negPartL); this is exactly the already defined CancelModel.uq. Compose its hasFDerivAt with A and rewrite B. Do not assume either derivative rate as an input.

## Direct frozen source anchors only

- C/native_cancel_flow_laws/source/NativeCancelFlowLaws.lean:67–81 SAME k/Phi/hcurve producer (root supplied commit7cac8638a4b79b50126fbe156a8dc82a5ea84bba).
- C/native_cancel_field_assembly/source/NativeCancelFieldAssembly.lean:64–84 actual qModel/field/qChartZ;253–263 exact q-pullback. k.field is the original actual S, no alternate model field.
- C/native_qchart_z_formula/source/NativeQChartZFormula.lean:160–191 full RAW qZ producer (eb7f5a8f3a8954c7b5188976cc5bef7c24655af0); native_cancel_middle_field_spec/source/NativeQChartZTarget.lean: actual full formula. REUSE, no product ODE work.
- D/DS-189-native-qpositive-coefficient/source/NativeQPositiveCoefficientTarget.lean: qPositiveCoefficient definition. Its nonzero theorem is not a negativity theorem.
- C/reference_cancel_model_native_port/source/NativeCancelModel.lean: existing posPart/uq model and qPerturbation formulas (uq_apply/add/smul around594–606, posPart/uq_qPerturbationField at748–754).
- Reference CancelFlow.lean:359–437 and direct CancelFlowQ.lean:857–868/1063–1091 only as the actual first consumer; no full reference bank rebuild.

## Actual validation / freeze

Target001 already compiled clean with official Lean4.35.0. Env inherits the frozen SAME-flow environment and existing CP3/DS189 objects, with only this own objects directory prepended. No source/object modifications to dependencies and no old-bank builds.

After actual main succeeds, run environment/run_audit.py. It requires the actual matching current main receipt, checks the frozen target/gate template and copies the strict audit only if safe, then compiles the NEW OWNED Audit. The gate audits ALL own target/main declarations including private/generated and rejects owned axioms/sorryAx/unsafe/partial/implementedBy, allowing only propext/Classical.choice/Quot.sound. A named exact raw target example is separately checked. Do not weaken the target or gate.

Write actual REPORT.md with exact NEW-flow scope, pointwise source reuse and all failures. Run environment/finalize.py only after real proof and audit. It validates every own source, source-bound snapshots/logs/objects/environment, frozen dependency identities and exact audit markers, then emits READY_FOR_COMMIT.json. Honest compiled helpers may use --partial with the exact full target explicitly UNPROVED; no full marker. Independent review PENDING, human expert NOT_REVIEWED, original theorem NOT_COMPLETE. Root handles commit/integration/actual launch.
