# CX-ACTUAL-WHOLE-CALIBRATED-HALFHANDLE — CP1 and CP2 author ready

Import `ActualWholeCalibratedHalfhandleLaws`; namespace `Poincare4D.ActualWholeCalibratedHalfhandle`.

The public producers `exists_original_bottom_whole_calibrated_halfhandle` and `exists_original_top_whole_calibrated_halfhandle` take the SAME original `R`, the existing actual collared neat tube `C`, the saved source-safe chart `H`, and the original signed scalar derivatives `h′(0)<0<h′(1)`. They construct `BottomWholeCalibratedHalfhandle R C H` and its top counterpart, with no desired map, retiming, collar, range, level or anchor certificate as input.

## CP1: one whole five-dimensional physical map

The model is literally `(unitInterval × closedBall (0 : Fin 3 → ℝ) r) × unitInterval`, with the existing sup norm. The positive radius is selected internally as `min C.neat.radius (C.width/2)`. The whole base is definitionally the original `C.neat` restricted only in radius, keeping its original chart, correction and transverse labels. ONE actual compact collar `L` of this entire fixed base is produced in the SAME original W.

The actual global interval-control theorem chooses one globally smooth scalar `k`. Continuity of `k` at `(0,0)` and `(1,0)` gives a single positive native width `ε`, small enough for both original collar germs, the native collar width, and the scalar control width. The full map is

`E((t,v),s) = L.map ((k(t,ε*s),v),(ε/L.width)*s)`.

The first argument is a genuine typed point in the original closed tube. The actual parameter map preserves `v`; the positive clock recovers `s`; strict scalar fiber order recovers `t`. Thus its full closed-box embedding is proved, then composed with the actual compact collar embedding.

For BOTH physical ends the source proves:

- `closed_embedding`: the entire actual five-dimensional map is a closed embedding.
- `zero_original`: the ENTIRE original four-dimensional tube, with the same correction and labels restricted to r, is retained exactly on `s=0`.
- `native_time`: actual native time is `ε*s` at bottom and `1−ε*s` at top.
- `base_original_range` / `native_base_range`: every retimed physical base point, for ALL parameters, lies in the old `C.neat.map` whole closed range. The top base remains genuinely U-valued.
- `in_neighborhood`, physical-end membership iff `s=0`, and opposite-end exclusion.
- Saved `H` chart source and point formulas, original correction identity, original safe-domain membership, and normalized collar clock at most one half.

The SAME chosen scalar's smoothness, axis/middle/off identities, positive derivative, strict monotonicity, endpoint germs, interval bounds and strict-interior bounds are retained in the output parameters for later consumers.

## CP2: both entire attached feet have original height a

`attached_foot_height` and `feet_height` prove `R.function(E q)=a` whenever the ORIGINAL time label is `0` or `1`, for every transverse label in the full closed disk and every inward clock in the full closed interval. Endpoint output windows ensure the retimed scalar is inside the actual original `C.readout` germ. That readout, the global scalar endpoint calibration and the original foot level give the claimed original W height. The original level is derived from the original closed foot disk and axis; it is not a new hypothesis.

## Validation and claim boundary

All four math source modules compile warning-free with official Lean 4.35.0. The single complete audit checks **184** owned declarations, including generated/private declarations, with only `propext`, `Classical.choice`, `Quot.sound`; no unsafe, partial, implemented-by or owned axiom. All current source/object hashes match their receipts. Direct imported source/object bindings match the frozen author receipts, including interval-control proof `6452be832cbf96b316930daa38559fdde262c115`. Separate read-only semantic review found no substantive defect.

**CP3, the exact preimage of the actual retained set as the two attached feet, is not proved here. Native C∞ ambient extension, middle avoidance, relative manifold/free-face geometry and exchange are also not claimed.** The middle avoidance and native extension consumers remain separate. No old dependency rebuild, Git or Engine writes occurred.
