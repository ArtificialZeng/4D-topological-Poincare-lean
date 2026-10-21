# DS198: actual same-field q positive-square Lyapunov derivative

WORKING DIRECTORY: /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-198-native-qpositive-lyapunov
WRITE EARLY: source/NativeQPositiveLyapunov.lean
BUILD: python3 environment/build.py NativeQPositiveLyapunov

Prove EXACT terminal `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof : nativeQPositiveLyapunovTarget`. Two coherent checkpoints in this one module:

CP1. For original W/raw D/F/g and SAME Cfull/canonical k, actual q-ball N^2<3epsilon, prove qPositiveRate k y<0 EVERYWHERE in that ball. Inside actual orientedTube use YOUR existing DS1974dadcfd2 nativeQPositiveNegativeTarget_proof; outside use the literal -theta definition and existing theta_pos of actual k.rq. Do not redo coefficient_core_neg, qZ, field identities or flow ODE.

CP2. For ANY actual same-k.field Flow Phi+hcurve and actual local q-ball membership, combine CP1 with Codex recovered original three-rate theorem39472a5f to produce true HasDerivAt positive-coordinate norm square with its LITERAL rate, rate<=0 and (rate=0 iff posPart=0). Both axes and origin retained; no Good/Boundaryless/desired rate/nonaxis/stay/escape certificate. This is the real first Lyapunov input for reference qRegion finite exit1063-1098; it does not prove finite exit on its own.

MINIMUM reading: own frozen Target+successful Target002 log; own existing DS197 source last actual wrapper; C/native_cancel_qchart_flow_ode_recovery/source/NativeQChartFlowODERecovery.lean last raw terminal (including its actual q-coordinate inverse-ball extraction); original DS196 Target definitions qPositiveRate/qPositiveCoefficient. Raw same original Target unchanged except requested real conclusions. Codex's existing raw recovery gives .2.1 of the derivative conjunction; reuse it directly, never import failed D/NativeQChartFlowODE. Existing main raw proof also demonstrates the actual left_inv/norm bound for the local q-ball coordinate. No broad API inventory. All needed scalar sign/norm-square algebra is standard; deriving a sign from nonzero alone is prohibited.

Write real own main and compile within first five tool calls. Preserve real failures/snapshots. Keep helpers in the main, no probe forest. Root handles Git, shared state, model launches and old libraries. Own only this scope; do not change target, predecessors, other authors, security/accounts/payments or budgets. No second writer.

After actual main success: python3 environment/run_audit.py (frozen all-owned target/main std3+safety and exact raw consumer). Write REPORT.md (what actually proved, remaining q-axis/compact-region/finite-exit gaps, actual failures), then python3 environment/finalize.py to produce source-bound READY_FOR_COMMIT.json. Root host commits after writer ends. No sorry/admit/custom axiom or partial/unsafe/implementedBy accepted. Original theorem NOT_COMPLETE; human NOT_REVIEWED.

Actual scope setup commit: b763ca1e00ab0058daf091f5c3c024ed662ea1f7
