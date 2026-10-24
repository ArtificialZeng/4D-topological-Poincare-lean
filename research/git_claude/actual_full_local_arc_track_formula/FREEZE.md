# Freeze: CL-RESUME-FULL-LOCAL-ARC-FORMULA

- **Build.** `source/FullLocalArcTarget.lean` is built as `build/FullLocalArcTarget-001.json`:
  - exit 0, zero warnings, std3, peak 3.84 GB;
  - source `666ce69d14b1…`, olean `6a04c9787e1c…`, environment `afb68b625184…`;
  - byte-identical to probe run `002`.
- It is committed BEFORE any proof.
- Run `001` was a definitions-printing diagnostic (`build/probes/Defs.lean`), kept.
- **Environment.** My objects directory, then root's COMMITTED `actual_local_track_branch_readout` LEAN_PATH verbatim (1108 entries). The new module names `FullLocalArc*` were checked unused on it. The target imports only `ThirdCoreRadialMain`.
- **Names.** `arcLongitudinal s τ = lineMap (leftParameter s) (rightParameter s) (2τ)` and `arcCoordinates s τ = localCoordinates s (arcLongitudinal s τ, 0, 0)`. These are the contract's literal expressions.
- **`fullLocalArcTarget`.** For all `T`, `w`, `τ ∈ Icc 0 (1/2)` (closed) and `t : I` (all of it), there is `p : LocalPatch s` with:
  - `thirdCoreTrack T w t ((circleCoordinate m).symm (τ : loopCircle)) = blockIn T 1 v (localInclusion (T.sign 1 v) j p)`;
  - `closedRealization s p = (((1-t)/8 + (1+t) max σ 0) • e^{iθ₁}, ((1-t)/8 + (1+t) max (-σ) 0) • e^{iθ₂})`, with `(σ, θ₁, θ₂) = arcCoordinates s τ`.
  BOTH signs are covered, and there is no premise.
- **`localArcPiecesTarget`.**
  - Positive sign: `left/right = ∓1/8` and `localCoordinates false (L, 0, 0) = (-L, π/2, π/2)` for EVERY `L`.
  - Negative sign: `left = π/2 - 1/8` and `right = 3π/2 + 1/8`, with three pieces:
    - `L ≤ π/2`: `(π/2 - L, π/2, π/2)`;
    - `π/2 ≤ L ≤ 3π/2`: `(0, L, L)`;
    - `L ≥ 3π/2`: `(3π/2 - L, 3π/2, 3π/2)`.
  - For both signs, `|σ| ≤ 1/8` on the whole arc.
- **Full target.** `fullLocalArcFormulaTarget = fullLocalArcTarget ∧ localArcPiecesTarget`, with the literal raw consumer `fullLocalArcFormulaExactRaw`.
- **Checks before freezing.** The SDR algebra was checked by hand:
  - `σ ≥ 0`: coefficients `(2σ/(1/8+σ), 0)`, needing `σ ≤ 1/8`;
  - `σ ≤ 0`: coefficients `(0, -2σ/(1/8-σ))`, needing `-σ ≤ 1/8`.
  The pieces were checked against the printed ORIGINAL `graph`, `angleMap`, `epsilon`, `phaseConstant`, `left/rightParameter` and `gap = 1/8`. The closed arc needs no separate endpoint extension: `τ = 1/2` is the first-half branch of `Path.trans`.
