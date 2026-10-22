# DS207 prepared harness

Status: READY FOR ONE AUTHOR RUN, not a proof acceptance. Only OriginalOutsideBaseTarget-001 has compiled. The main and expanded consumer do not exist yet; the audit has not been compiled. No model call, claim, or new mathematics was performed during preparation.

The frozen target source, Target001 source snapshot, receipt, log, object, and existing environment hashes match. SUPPLIER_PINS.json binds the direct LocalSignedRadial-002 source/receipt/log/snapshot to author commit 6fef98ffffd78583d53d04c8154da395f3c9cc9a and checks its first-resolved object. Two named inherited interfaces are pinned as current bytes, without a new dependency audit or bank rebuild.

The author may create only OriginalOutsideBase.lean and OriginalOutsideBaseConsumers.lean as logical modules, plus honest REPORT.md/HANDOFF.json and append-only build evidence. Never edit OriginalOutsideBaseTarget.lean, TARGET_FREEZE.json, environment.json, build.py, AuditOriginalOutsideBase.lean, finalize.py, PREPARATION.json, or supplier pins. Report a harness issue to root instead of bypassing a gate. The main theorem is Poincare4D.ActualOriginalOutsideBase.actualOutsideBaseTarget_holds. The consumer actualOutsideBaseTarget_expanded must spell out the literal full forall telescope and body, including the native manifold instance. The audit checks both theorem types definitionally against the frozen Prop without additional premises.

Run from this scope:

```
python3 build.py OriginalOutsideBase OriginalOutsideBaseConsumers AuditOriginalOutsideBase
python3 finalize.py
```

The audit enumerates all target/main/consumer constants, including private/generated declarations, checks transitive standard-three axioms and rejects owned axioms, unsafe, partial and implementedBy declarations. The audit itself introduces no logical declarations. Finalization requires source-stable official compiler receipts, exact snapshots/logs/current objects, a frozen environment, exact-type audit markers and all-owned count reconciliation. It records accepted warnings, private/internal counts and exact source hashes. No whole-bank rehash or dependency rebuild occurs.

build.py uses the inherited 180-second compiler subprocess timeout. No live RSS cap is claimed. The outer existing queue gives one author run 1200 seconds / 40 steps. Preserve every failed attempt. Finalization enforces the host protocol limit of 64 files and excludes only local objects/scratch/cache; do not delete failures to evade this limit. No READY_FOR_COMMIT.json or FINAL_VERIFICATION.json is created until the actual main, expanded consumer and audit all pass. Failure leaves WIP and an honest residual report.

This is only the outside BASE restriction and open-hole membership theorem from the supplied full-room h. It does not construct h for generic S or prove a normal-factor product, complete port traces, marked quotient comparison, Casson standardness, DET or full Poincare theorem. C4 supplies h separately; root composes the subsequent outside product/trace leaf.
