# DS200: exact two q-region numeric width outputs

## Result

The exact frozen terminal

`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionWidthTargets.nativeQRegionWidthTarget_proof : nativeQRegionWidthTarget`

is proved and author-compiled in `source/NativeQRegionWidth.lean`
(receipt `build/NativeQRegionWidth-001.json`, exit 0 on the first actual
attempt; source sha256 `11acae77ead4ba0c08de84857db52ec7090d126a01ea0b457f61bc76de8cf314`,
olean sha256 `5eae7573d3bcef4ddd4101b3b86587b5e8c63067f1da7fc52b9ed16568964984`).
The frozen target `source/NativeQRegionWidthTarget.lean` is unchanged
(sha256 `1a6e34c7df077953185ba87a9f3f055e3b69ac2e1f1f9968ebfcac21c60289d5`).
No `sorry`, `admit`, custom axiom, `partial`, `unsafe`, or `implementedBy` is
used.  The owned-module safety audit printed `DS200_ALL_OWNED_STD3_SAFETY_PASS`
and reports only `propext`, `Classical.choice`, `Quot.sound`.

## What was actually proved

For the SAME raw `D`, `F`, `g`, `ε`, `C`, the SAME `K`, and the existing
`G : GoodCancelConsts.NativeGood C K hg hε hchart hlt`, with
`k = GoodCancelConsts.parameters C K hg hε hchart hlt`:

1. `0 ≤ (GoodCancelConsts.νm C K)^2 + K.τ^2*k.uB^2 + 2*K.δ^2`
   (`nativeQRegionWidth_radicand_nonneg`): a sum of squares, closed by
   `sq_nonneg` plus `mul_nonneg`.
2. `(GoodCancelConsts.νMax C K hg hε hchart hlt)^2 =
   (GoodCancelConsts.νm C K)^2 + K.τ^2*k.uB^2 + 2*K.δ^2`
   (`nativeQRegionWidth_nuMax_sq`): unfold the literal
   `νMax = Real.sqrt (...)` and apply `Real.sq_sqrt` to (1).
3. `k.uB^2 + 2*(GoodCancelConsts.νMax C K hg hε hchart hlt)^2 < 3*ε`
   (`nativeQRegionWidthTarget_proof`): rewrite (2) and combine the existing
   `G.hδq : 4*K.δ^2 < 3*ε-(1+2*K.τ^2)*k.uB^2-2*(νm C K)^2` by `nlinarith`.

No geometric premise, changed constant, desired numeric assumption, or new
axiom is introduced.  No compactness, chart-continuity, q-coefficient/rate, or
exit result is reproved; the only inputs are the literal definitions already in
`NativeGoodCancelConstsTarget` and the existing `G.hδq`.

## Frozen gate inconsistency (blocks full audit/finalize)

The frozen `environment/Audit.lean.txt` and `environment/finalize.py` do not
name the numeric width terminal required by `TASK.md`.  They are the DS199
geometry gate with only the namespace/module/status strings renamed: the
checked identifiers were left as the downstream six-field geometry producer.

* `environment/Audit.lean.txt` lines 31-32 check
  `...NativeQRegionWidthTargets.nativeQRegionGeometryTarget_proof`;
* its exact example is typed at
  `NativeQRegionWidthTargets.nativeQRegionGeometryTarget`;
* `environment/finalize.py` still records
  `"exact_target": "...NativeQRegionWidthTargets.nativeQRegionGeometryTarget"`
  and `"required_producer": "...nativeQRegionGeometryTarget_proof"`.

Running `python3 environment/run_audit.py` therefore passes the owned-module
part and fails only on those stale names (receipt `build/Audit-001.json`,
exit 1; log `build/Audit-001.log`):

```
Unknown identifier `...NativeQRegionWidthTargets.nativeQRegionGeometryTarget_proof`
Unknown constant   `...NativeQRegionWidthTargets.nativeQRegionGeometryTarget_proof`
Unknown identifier `NativeQRegionWidthTargets.nativeQRegionGeometryTarget`
Unknown identifier `NativeQRegionWidthTargets.nativeQRegionGeometryTarget_proof`
```

The six-field geometry producer is a separate task.  Codex's already-compiled
consumer `NativeQRegionGeometryRecoveryCore.geometry_of_numeric` lives in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_qregion_geometry_recovery/`,
but it is NOT on this scope's frozen `LEAN_PATH`: importing it here yields
`unknown module prefix 'NativeQRegionGeometryRecoveryCore'`.  `TASK.md`
explicitly says not to reprove compactness, chart continuity, q
coefficient/rates, or exit, so that geometry target is out of scope.  The
geometry target named by the frozen gate is therefore UNPROVED in this scope,
and a full `finalize.py` cannot honestly succeed until root corrects the gate
identifiers (to `nativeQRegionWidthTarget` / `nativeQRegionWidthTarget_proof`)
or runs the separate Final assembly in an environment that contains the Codex
consumer.

## Preserved actual executions

* `build/NativeQRegionWidth-001.json` / `.log`: exit 0, first actual main
  compile; contains the `#check`/`#print` of the exact terminal type.
* `build/Audit-001.json` / `.log` / `.source.lean.txt`: exit 1, the frozen
  audit's four `unknownIdentifier` errors above; the owned STD3 section still
  printed `DS200_ALL_OWNED_STD3_SAFETY_PASS`.
* `environment/finalize.py` (full) was run and stopped at
  `Latest actual compile failed: Audit`; no `READY_FOR_COMMIT.json` was
  produced because the full gate's geometry target is not proved here.  A
  `--partial` handoff was deliberately not forced: its stale DS199 fields
  would record `actual_same_field_qregion_width_proved: false` even though the
  width terminal compiled, so the source-bound receipts and this report are the
  honest record instead.

Suggested minimal gate correction for root (do not apply from this scope):
in `Audit.lean.txt` replace `nativeQRegionGeometryTarget_proof` /
`nativeQRegionGeometryTarget` by `nativeQRegionWidthTarget_proof` /
`nativeQRegionWidthTarget`; in `finalize.py` set `exact_target` and
`required_producer` to the same numeric width names.  The separate Final
geometry assembly additionally needs the Codex
`NativeQRegionGeometryRecoveryCore` objects directory on `LEAN_PATH`.

## Honest scope

* Only the two literal numeric width outputs are claimed.  `qRegion`,
  coordinate compactness, chart-source membership, axis height, finite exit,
  cancellation, `FullCancelConsts` existence, Good, and the original theorem
  are not proved here.
* The original theorem remains `NOT_COMPLETE`; human review remains
  `NOT_REVIEWED`.


## Root administrative correction after author writer ended

The stale root gate/finalizer identifiers were corrected to the actual numeric width target. Original template/preparation/finalizer bytes and failed Audit001 remain. Mathematical source and successful main001 environment/source bytes were not changed. Root ran strict Audit002 successfully: all10-owned standard-three-axiom/safety plus exact raw width target/example. The only accepted scope is the author-proved two numeric outputs. No extra model call or original geometry/exit proof is claimed.
