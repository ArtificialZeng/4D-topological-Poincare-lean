# Proposed next Claude task: actual pointwise p-radial Lyapunov sign

Status: exact target/type preparation only. The main mathematical target is OPEN; no writer is launched by this packet.

Suggested exclusive author scope: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_p_radial_sign` (absent when this packet was prepared). Root chooses and dispatches it. This packet writes only its new Codex scope.

## Frozen literal target

Import `NativePRadialSignTarget` from this packet's objects. Prove exactly

```lean
namespace Poincare4D.NativeRelativeCriticalSwap.PRadialSign
 theorem nativePRadialSignTarget_holds [T2Space P] :
   PRadialSignTargets.nativePRadialSignTarget
     (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
```

The full literal statement is in `source/NativePRadialSignTarget.lean` and the actual expanded type in `exact-types.txt`. Do not change it or assume the new sign conclusion. A proposed simpler intermediate is permitted only with the complete final target retained.

Inputs are the original physical-boundary capped W, original D/F/g, hp/hq, smooth g, epsilon positivity, the raw chart inequalities and height gap, SAME C and K, and explicit already-produced `G : NativeGood C K ...`. G is a legitimate proved upstream dependency from `ebb4c70ef875bb84f76cd5f00d29768c45d14447`. No desired radius, pReversalWeight bound, norm derivative, dot/axial sign, exit, or Boundaryless certificate is an additional input.

Output a radius rhoS internally, retaining the existing canonical radius bounds and cut >=9/10 control. For EVERY y in the literal reference coordinate region

```
N(y) <= rhoS OR
 (rhoS <= N(y) AND N(y) <= rhoB AND tau^2/4 <= axialDefect e1 y)
```

output the existing literal pReversalWeight <=1/10 and BOTH new conclusions:

```
radialDefectRate C.e1 y (PChartFlowRates.actualPVelocity k y) <= 0
radialDefectRate C.e1 y (PChartFlowRates.actualPVelocity k y) = 0
  -> radialDefect C.e1 y = 0
```

Here `k := GoodCancelConsts.parameters C K ...` is the SAME actual assembled field's parameters. `actualPVelocity` is the proved literal p-chart pullback RHS, not the old D.V and not a selected auxiliary vector. The origin is included in the first region branch. The equality-implies-zero-defect statement is required, not just a nonpositive rate.

## Reference and fixed suppliers

- Exact source: reference `Cancellation/Flow/CancelFlow.lean:1641–1695`, with its algebraic negative-sum formula at1608–1619. No further geometric premise appears in that source theorem. The physical p-ball inequality follows there from `N<=rhoB`.
- Same-model angular radius/weights: `NativePAngularControl`, commit `8894c091281426e0c4ed73eb63d75fb519def3f2`, public `PAngularControl.nativePAngularControlTarget_holds`. Reuse its produced rhoS and controls; do not reprove radius selection.
- Actual pointwise velocity and actual same-field coordinate/radial curve derivatives: `NativePChartFlowRates`, commit `9567a6022334d8b8b0d34137e0d7e964025c43c3`. Public `PChartFlowRates.actualPVelocity`, `coordinate_rate`, `radialDefect_rate`. The velocity definition in its frozen Target is exactly the existing p-pullback formula. This task itself is pointwise, so it needs no new Flow hypothesis.
- All-point scalar defect/rate: `NativePChartRadialDefect`, commit `6faf20e7278b78c169b91989adb19ff28c22a7f7`. Reuse `radialDefectRate_zero` for the origin; the existing `hasDerivAt_radialDefect` never differentiates bare norm at zero.
- Existing actual orthogonality is `CancelHdB.pChartZ_orth` in `NativeCancelHdB.lean:219–237`. Its exact hypotheses are raw regular band, level and chart bounds and actual tube membership; supply them from the same canonical data. Do not introduce orthogonality/positive axial Z as desired input. K.hdB gives the actual differential sign within its already proved support range; the zero-zeta branch must use existing actual field geometry, rather than presuming a strict sign there.
- Existing actual model `dot`/`axial` and p-perturbation identities remain in `NativeCancelModel`. Reuse rather than rebuild reference whole banks.

The natural proof is the reference split at y=0, then the actual expanded negative-sum identity, existing angular control, theta positivity, unit-axis C.e1 and the genuine actual transverse term control. This is guidance, not a discharged sign proof.

## Consumer and acceptance

The first real consumer is actual same-new-flow p-inner-angular finite exit, the counterpart of reference `CancelFlow.lean:1776–1787` and the later p-closed-ball-to-middle argument. This task proves only the pointwise sign and zero-defect consequence, not exit, axis speed, new-field global escape, cancellation, DET or product. No task overlap with q-side derivative work or the already-proved middle finite exit.

Author must use the official435 compiler on new owned modules, retain every failed attempt and source snapshot, then run one all-new-owned/private/generated transitive std3/safety gate and an exact frozen-target example. No old bank rebuild. Root manages Git/state/dispatch. The preparation receipts here prove only that the exact target is well typed, not its existence.
