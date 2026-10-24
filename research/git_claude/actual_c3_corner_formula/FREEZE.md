# Freeze — CL-ACTUAL-C3-CORNER-FORMULA

- `source/CornerTarget.lean`: built by `environment/build.py` into `build/CornerTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `002`. Committed BEFORE any proof.
- **Stage 1.** Frozen: `Poincare4D.ActualC3CornerFormula.cornerFormulaTarget`, with its raw consumer `cornerFormulaExactRaw`. The text is the contract's verbatim, with `cornerRadii` defined exactly as displayed. There are no notation changes.
- **Pre-freeze algebra check**, against the actual definitions (probe `001`):
  - `coefficient C a b = min 1 (max 0 (C (a-b)/a))`, with `C = portRadius/(portRadius-normalRadius) = 2`.
  - The retraction scales each coordinate by its coefficient, and the homotopy is `lineMap z (retraction z) t`.
  - `polarMap` uses the radii `normalRadius + max (±s) 0`.
  - For the positive sign, `radialLongitudinal = r - 1/8` and `localCoordinates (L, 0, 0) = (-L, …)`, so `s = 1/8 - r`. Also `gap = 1/8`, so the local time `4r` lies in `[0, 1]` on all of `0 < r < 1/4`.
  - `r ≤ 1/8`: the start radii are `(1/4 - r, 1/8)`, the coefficients `(2(1/8-r)/(1/4-r), 0)`, and the time-`t` radii `(1/4 - (1+t) r, (1-t)/8)`.
  - `r ≥ 1/8`: the start radii are `(1/8, r)` and the time-`t` radii `((1-t)/8, (1+t) r - t/4)`, root's `trackRadii`.
  - Both agree with `cornerRadii`; at `r = 1/8` both give `((1-t)/8, (1-t)/8)`. No contradiction was found.
- **Stage 2** (one-sided derivatives at `t = 1/8`) will be frozen separately, before its proof.

## Stage 2 freeze (after the Stage 1 proof `7dddb35fb`)

- `source/CornerStage2Target.lean`: built into `build/CornerStage2Target-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `008`. Committed BEFORE its proof.
- **`physicalCornerTarget`.**
  - Left and right `HasDerivWithinAt` of the displayed physical curve at `r = 1/8`, on `Iic`/`Ici`.
  - Both velocities are nonzero and not proportional.
  - `¬ DifferentiableAt`.
  - The Stage 1 link: the ORIGINAL track at `t = 1/8` realizes the physical curve on `0 < r < 1/4`.
- **`nativeCornerTarget`.** There are an `ieFamily` index `i` and a constant `c` such that, near `r = 1/8`, the ORIGINAL map `nativeCurve r = truncC3Map (Sum.inr (1/8, radialSource r))` equals the literal chart value `fMap i (physicalCurve r + c)`. Also `¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (nativeCurve T w) (1/8)`.
- **Scope.** No claim about smooth reparametrizations, immersions, rounding or Freedman.
