# DS195 — actual selected-sheet axial-defect sign radius

## Exact terminal proved

`Poincare4D.NativeRelativeCriticalSwap.NativeSheetDefectSignTargets.nativeSheetDefectSignTarget_proof`
proves exactly

`Poincare4D.NativeRelativeCriticalSwap.NativeSheetDefectSignTargets.nativeSheetDefectSignTarget`

as frozen. The target source `source/NativeSheetDefectSignTarget.lean` was not edited;
its SHA-256 remains `b09fc649d1bbf91c8e801e532527838931ba189358c3139c50cc31806419be75`.

The literal inputs are the SAME original physical-boundary `W`/`g`/`D`/`F`, the
SAME `hg`/`hp`/`hq`, `ε > 0`, the original raw `r₀² < 2ε` and `8ε < rm²`
bounds, the raw level gap `g p + 2ε < g q`, and the SAME already produced
`C : CanonicalBufferCone D F hp hq ε`.  The explicit `T2Space P` binder is
retained.  No `FullCancelConsts`, no `Good`, no desired sign radius, no desired
sign inequality, no `hreg`, and no successful capture certificate is an input.

The conclusion is the literal actual claim: there is a genuine `r > 0` such
that for every nonzero actual transverse `v` with `‖v‖ < r`,

```
axialDefectDifferential C.e₁ (Y v) (pChartZ F hp hq (g q-C.data.ν) C.data.ν (Y v)) < 0
```

where `Y = pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀`.
No toy `Y`/`Z`, no inner-product substitute, and no weakened nonzero/chart
condition is used.

## What was actually proved

1. **Raw canonical specialization.**  `CancellationBufferTargets.nativeCancellationBuffers`
   (DS184) is called on the SAME `D`/`F`/`hg`/`hp`/`hq`/`ε`/`hchart`/`hlt`.
   It yields the actual `2γ < 3ε`, `3ε < rm p²`, `g p + r₀²/2 < C.data.lo`,
   the open regular-flow band in the actual `regularFlowDomain (g q-C.data.ν)`,
   `g q-C.data.ν ∈ Ioo a b`, and the strip bounds.  `AxisData`'s actual
   heights/base bounds/lo bound/levels then yield
   `g p+C.data.γ ∈ Ioo a b` and `lo < c₁ < c₂ < hi`.  No final premise is added.
2. **Actual public whole-p-ball hdB.**  `CancelHdB.native_cancel_hdB` is called
   on exactly this `C.data` (actual `hkp`, `hkq`, `hν`, `hγ`, `u_mem`, `u_pure`,
   `u_sq`, `y_mem`, `y_sq`, `entry`, `C.σ`, and `C.sigma_forward`).  It produces
   a genuine `δ > 0` and its literal differential inequality on the actual
   oriented tube.  The proof-local `hlevel` derivative/inner-product argument
   inside `native_cancel_hdB` was NOT unfolded or repeated.
3. **Actual public level transition.**  `LevelTransition.native_level_transition`
   is called with the SAME raw band, the SAME `C.data.u₀`/`C.data.y₀`, and the
   actual `C.data.entry`.  It produces `rT > 0` and, for `‖v‖ < rT`, the actual
   `N(transitionSheet) < rm q`, `H(v)` in the original open `p` model ball,
   `N(Y(v))² = 2γ`, and `ζ(H(v)) = v`.
4. **Genuine chart inverse and tube.**  `χ_p(Y(v)) = H(v)` is obtained exactly
   by `(D.chart p hp).symm_image_eq (D.modelBall_subset_image_ball p hp hHp)`,
   the same actual `hchiY` pattern used publicly in `NativeCancelHdB.lean`.
   `LevelTransition.H_mem_tube` then proves genuine `nativeTransverseTube`
   membership from the actual sheet radius.
5. **Forward selected-sheet identity.**  `LevelTransition.π_H` plus the q-chart
   left inverse proves `nativeTransverseCoordinates(H(v)) = transitionSheet … v`.
   This orientation is forward, not circular through `w_eq_sheet_zeta`.
6. **Literal scalar orientation.**  `LevelTransition.negPart_sheet` gives the
   unique negative q-coordinate as
   `α(v) • negativeCoordinate(u₀)` with
   `α(v) = sqrt(2ν + ‖v‖²)/sqrt(2ν) > 0` because `ν > 0`.  Therefore
   `C.σ * negativeCoordinate(w(H(v))) = α(v) * (C.σ * negativeCoordinate(u₀)) > 0`
   by the actual `C.sigma_forward`; the scalar sign is computed, not assumed.
7. **Strict positivity and the chosen radius.**  The actual `ζ(H(v)) = v` and
   `v ≠ 0` give `0 < ‖ζ(χ_p(Y(v)))‖`, and `‖v‖ < δ` follows from
   `r = min rT δ`.
8. **Apply the public hdB and close the exact axis.**  The public `hdB` is
   applied to the actual `Y(v)` with the actual tube, orientation and `ζ`
   premises.  Its axis is `transitionAxis C.data.y₀`; the target's `C.e₁` is
   rewritten by the actual `C.e₁_eq` and `AxisData.axis` to definitionally the
   same normalized original axis (no fresh axis, no axis-identification input).

The bridge is the consumer interface needed by the later
`Good` `deltaDoublePrime`/`hLsigma` selection: a real internally produced
positive raw-`C` sign radius.  It proves no full `Good`, no
`FullCancelConsts`, no modified-field escape, no cancellation, and no
DET/product/CH standardness.

## Actual validation

* Main `NativeSheetDefectSign`: official build receipt
  `build/NativeSheetDefectSign-005.json`, exit code 0, empty compiler log.
  Object `objects/NativeSheetDefectSign.olean`, SHA-256
  `6964a6521fc75381055ce9e8b9946658735c673877a2a6545ef77c2bfaa7a684`.
* Audit `Audit`: official build receipt `build/Audit-001.json`, exit code 0.
  The gate audited ALL owned declarations from both `NativeSheetDefectSign`
  and `NativeSheetDefectSignTarget` (COUNT 10), every one with standard-3
  axioms `[propext, Classical.choice, Quot.sound]`, and rejected
  axiom/sorryAx/unsafe/partial/implementedBy.  The named exact target example
  `exact_sheet_defect_sign_example` was separately checked with the same
  standard-3 axiom set.  Marker
  `DS195_ALL_OWNED_STD3_SAFETY_PASS` and
  `DS195_EXACT_SHEET_DEFECT_SIGN_PROOF` are present.
* The actual frozen supplier identities (9 sources, 3 objects) were inherited
  and not edited.  No dependency rebuild, no old-bank build, no active DS193
  or DS194 proof dependency, no Git/state/UI/model operation.

## Real failures preserved (no attempt erased)

* `build/NativeSheetDefectSign-001`: actual failure
  `Unknown identifier nativeTransverseTube` (missing
  `open NativeTransverseFieldTargets`), with the downstream unsolved goal.
  Fixed by adding the public namespace open.
* `build/NativeSheetDefectSign-002`: actual failure
  `Unknown identifier LevelTransition.pi_H` (the public spelling is `π_H`);
  and the `negativeCoordinate` rewrite left a folded right-hand side.
  Fixed with `LevelTransition.π_H` and an explicit `congrArg`/`simpa`.
* `build/NativeSheetDefectSign-003`: actual failure: `omega` could not see the
  chart index constraint in the `Fin` proof.  Fixed by rewriting
  `C.data.hkq` explicitly.
* `build/NativeSheetDefectSign-004`: actual failure: `congrArg` domain was
  annotated as `Fin k → ℝ` while `negPart` returns
  `EuclideanSpace ℝ (Fin k)`.  Fixed with the correct `EuclideanSpace` domain.
* `build/NativeSheetDefectSign-005`: actual success of the exact target.
* `build/Audit-001`: actual success of the strict all-owned gate.

## Status

Independent peer review: PENDING.
Human expert review: NOT_REVIEWED.
Original theorem: NOT_COMPLETE.
