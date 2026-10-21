# DS198: actual same-field q positive-square Lyapunov derivative

## Result

The exact frozen terminal

`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof : nativeQPositiveLyapunovTarget`

is proved and author-compiled in `source/NativeQPositiveLyapunov.lean`
(receipt `build/NativeQPositiveLyapunov-004.json`, exit 0).  The frozen target
`source/NativeQPositiveLyapunovTarget.lean` is unchanged.  No `sorry`, `admit`,
custom axiom, `partial`, `unsafe`, or `implementedBy` is used; the owned audit
shows only `propext`, `Classical.choice`, `Quot.sound`.

## What was actually proved

### CP1: strict sign of the literal rate on the actual q-ball

For the original raw `D`, `F`, `g`, `ε`, `C` and the SAME canonical
`k = canonicalFieldParameters D F hp hq hg hε hchart hlt C`, and for every
`y : Fin 5 → ℝ` with `morseNorm 5 y^2 < 3*ε`:

`qPositiveRate k y < 0`.

The proof splits on whether the actual chart point `(D.chart q hq).χ y` lies
in the actual canonical `k.middle.orientedTube`:

* inside the tube, it invokes the existing DS197 theorem
  `NativeQPositiveNegativeTargets.nativeQPositiveNegativeTarget_proof`
  (the actual strict `qPositiveCoefficient < 0` result), after identifying the
  canonical `k.middle` with `C.middleParameters`;
* outside the tube, it unfolds the literal definition
  `qPositiveRate k y = -ModelField.theta k.rq y`, identifies `k.rq` with the
  actual chart `(D.chart q hq).r₀`, and uses
  `ModelField.theta_pos (D.chart q hq).hr₀ y`.

No coefficient core, qZ formula, field identity, or flow ODE is reproved.
Both axes and the origin remain in the q-ball; no nonaxis hypothesis is used.

### CP2: exact Lyapunov derivative, sign, and zero set

For any actual same-`k.field` `Flow ℝ (CappedCylinder (U:Set P))` and any
actual local membership
`Φ s x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y^2 < 3*ε}`, the theorem proves
for `y t = (D.chart q hq).χ.symm (Φ t x)` and the literal
`rate = 2*qPositiveRate k (y s)*‖posPart (D.chart q hq).hk (y s)‖^2`:

* `HasDerivAt (fun t => ‖posPart (D.chart q hq).hk (y t)‖^2) rate s`;
* `rate ≤ 0`;
* `rate = 0 ↔ posPart (D.chart q hq).hk (y s) = 0`.

The derivative clause is taken directly from Codex's recovered original
same-field three-rate theorem
`NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds` (the recovered
`39472a5f` raw ODE terminal); no desired rate, Good, Boundaryless, nonaxis,
stay, or escape certificate is supplied.  The local membership is converted
to `morseNorm 5 (y s)^2 < 3*ε` using the actual chart inverse-ball extraction
(`hball`, `left_inv`, `R'`, `rm_lt_R'`), exactly as in the existing raw proof.
The sign then comes from CP1.  The zero set follows because the coefficient is
strictly negative (so `2*qPositiveRate` is nonzero) and
`‖posPart ...‖^2 = 0 ↔ posPart ... = 0`.  This keeps both axes and the origin
within scope; it does not assume the positive part is nonzero.

## Audit

`python3 environment/run_audit.py` passed after the final main build:
`DS198_ALL_OWNED_STD3_SAFETY_PASS`,
`DS198_EXACT_QPOSITIVE_LYAPUNOV_PROOF`,
`EXACT_EXAMPLE_STD3_SAFETY`; the exact raw consumer compiles and depends only
on the three standard axioms.

## Preserved actual failures

* `NativeQPositiveLyapunovTarget-001`: root repair receipt records the original
  missing-dependency search path failure; no mathematical source was weakened.
  `NativeQPositiveLyapunovTarget-002` is the successful exact target build.
* `NativeQPositiveLyapunov-001`: failed because `if_pos hmem` did not rewrite
  the `if` whose condition was stated through `canonicalFieldParameters`, and a
  redundant `dsimp only` made no progress.  Logs/snapshots are preserved.
* `NativeQPositiveLyapunov-002`: failed in the outside-tube branch because
  `k.rq` was not unfolded to the actual chart radius.  Preserved.
* `NativeQPositiveLyapunov-003`: exit 0 after using the explicit
  `k.middle = C.middleParameters` projection and the `Parameters.rq` equation
  lemma.
* `NativeQPositiveLyapunov-004`: exit 0 after removing one redundant unused
  helper; this is the finalized main source.

## Remaining gaps (honest scope)

* Only the positive-coordinate norm square `‖posPart hk y‖^2` is controlled.
  The q-axial coordinate/rate (the recovered `qAxialRate` clause) is available
  in the underlying three-rate theorem but its sign, zero set, and exit are not
  claimed by this target.
* The result is local to one actual q-ball and one actual local flow segment.
  No compact-region uniform estimate, no integration of the rate, and no
  finite-exit or escape theorem is proved.
* The reference `qRegion` finite-exit argument (lines 1063–1098) still needs
  this sign/zero-set input plus the missing global/compact-region and axial
  analysis; this module is only the real first Lyapunov input.
* No cancellation, `FullCancelConsts` existence, Good, Boundaryless, stay,
  nonaxis or escape certificate is proved.
* The original theorem is `NOT_COMPLETE`; human review is `NOT_REVIEWED`.
