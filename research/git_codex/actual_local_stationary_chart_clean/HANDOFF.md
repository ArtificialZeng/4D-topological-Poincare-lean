# CX-ACTUAL-LOCAL-STATIONARY-CHART-CLEAN handoff

Proof commit: `a0429d5511f969f712a1ec025936c7b8356912e6`.
Task contract: `fcc7e71ee`.
Author: Codex `/root/local_stationary_chart`.
Recorded: 2026-10-23T02:26:56.870811+00:00.

Proved API:
`Poincare4D.ActualLocalNativeStationaryChartClean.actual_local_native_clean_stationary_chart_from_fibers`.
Import `LocalStationaryCleanRaw` from this scope's existing objects directory.

Exactly the zero/sheet identities of D0 are localized to `D0.source`; the output
zero identity is localized to `D.source`. All other original hypotheses remain.
The proof retains the same forward representative D = D0, a uniform positive
epsilon on the whole compact central arc, and the entire stationary range iff
on D.source. The original closed map and complete central fibers are used to
remove remote sheets. No successful neighborhood iff is assumed.

The sheet hypothesis argument order is: t, v, membership of
`((t : Plane),(v : Plane)*Complex.I)` in D0.source, the existing shared-axis
equality, then the sheet equation. Actual source membership is derived at each
of the four formula uses in the proof.

`nativeGlobalStationaryCleanRecoveredTarget_holds` recovers the exact former
global target by consuming the local theorem. The existing local native band
consumer `12243a63c` already accepts the resulting source-local zero identity
after its coordinate conversion. The generic target-window construction is
reused from native cleaning source `60cf09e52`.

Final receipts: Target-001, Core-002, Raw-001, Audit-001. Official Lean 4.35.0;
ALL5, 1 generated declaration, 0 private, standard three axioms and safety PASS;
exact frozen/Main/raw and old-global-recovery types PASS; zero final warnings.
Current source, object, environment and wrapper hashes match every final receipt.
Core-001's incorrect rewrite failure is preserved and is not a successful gate.
Target was compiled and frozen before Core was written. Independent semantic
acceptance is pending; author verification is complete.

Remaining original geometric producer: construct actual D0 with its source-local
zero/sheet identities by composing the original ambient chart and adapted local
Euclidean chart, with their actual domain conditions. This theorem takes that
D0 explicitly; it does not supply it or add fresh geometric assumptions to the
original Poincaré theorem. Actual band corner compatibility is still needed by
the later gluing consumer. Original topological Poincaré remains incomplete and
unsubmitted; no embedded Whitney/DET/infinite Casson/cancellation/product result
is claimed.

Only this assigned scope was changed, using root's exclusive shared-index seal
window. No dependency rebuild, new model call, GUI control or public push.
