# Actual round lower-edge exit germ

This scope proves the exact source boundary formula needed to connect the original lens disk to the existing unit-circle exit clock. It does not construct full `ExitData` or prove clearing.

The fixed point is `q = -Complex.I`. It lies on `sphere 0 1` and outside the original `roundCorners = {-1,1}`. For every real `u` with `|u| < pi/4`, the actual imported `boundaryCurve q u = q * Complex.exp (u * I)` has real coordinate `sin u` and imaginary coordinate `-cos u`. Since `cos u > 0` there, the actual square root in `roundLensFormula` equals `cos u`. Consequently

```
roundLensFormula (boundaryCurve (-Complex.I) u)
  = WholeWhitneyCollar.diam ((1 + Real.sin u) / 2).
```

The original edge parameter `lowerExitTime u = (1 + sin u)/2` is globally smooth, lies strictly between 0 and 1 on that neighborhood, equals `1/2` at zero, and has `HasDerivAt lowerExitTime (1/2) 0`. In fact the proved derivative formula is `HasDerivAt lowerExitTime (cos u / 2) u` for every `u`. All boundary points on the stated neighborhood are genuine unit-circle noncorner points.

The composition theorem accepts only an actual source map `alpha` equal to the original formula on the whole closed unit disk and the original lower-edge equation for `beta` at every unitInterval parameter. With `delta = beta ∘ planeCoordinates.symm ∘ alpha`, it proves the pointwise identity on the explicit neighborhood and the genuine eventual equality at zero:

```
a (lowerExitTime u) = delta (boundaryCurve (-Complex.I) u).
```

The type is expressed with the same `(u : Complex)` real-axis evaluation used by `ExitData.boundary`. The extension `fun z : Complex => a (lowerExitTime z.re)` records that trace only: no immersion, rank, sheet chart, embedding or partial diffeomorphism is claimed for this extension. A genuine two-dimensional ambient sheet parametrization remains the responsibility of the later ExitData construction.

## Sources and exact declarations

- Original formula and corner set: `actual_round_lens_source_next_spec/source/RoundLensSourceTarget.lean`.
- Actual unit-circle clock: `research/core_reembedding/CleanDiskExitArc.lean`, namespace `Poincare4D.CoreReembedding.CleanDiskExitArc`.
- Actual `planeCoordinates`: imported with the existing original mixed-position target and collar bridge.
- Source producer: `Poincare4D.ActualRoundExitGerm.roundExitSourceTarget_holds`.
- Composition producer: `Poincare4D.ActualRoundExitGerm.roundExitCompositionTarget_holds`.
- Direct pointwise and germ APIs: `lower_exit_composition_value`, `lower_exit_composition_germ`.
- Literal expanded consumers: `actual_round_exit_source`, `actual_round_exit_composition`.

A bounded search in the actual round-source and core-reembedding sources found the existing circle clock but no existing identical roundLensFormula/lower-edge formula. This scope does not duplicate the concurrently assigned global alpha/homeomorphism construction or the source-coordinate transport of finite exceptional sets.

## Validation

The target was frozen and compiled as `RoundExitGermTarget-001` before the proof files were written. `TARGET_FREEZE.json` records its exact unchanged bytes. Core002, Main002 and Raw001 all compiled successfully with the official Lean 4.35.0 toolchain and print only `propext`, `Classical.choice`, `Quot.sound` for their respective producer/consumer conclusions. The two failed development attempts Core001 and Main001 are retained, with their exact source snapshots and error logs; neither is counted as a successful proof.

The all-owned gate checks both producer types against their frozen target constants, the complete raw types by definitional equality, every owned module origin including any private/generated declarations, transitive axioms, and axiom/unsafe/partial/implementedBy flags. Actual `AuditRoundExitGerm-001` exited 0: ALL 38, split Target 6 / Core 24 / Main 5 / Raw 2 / Audit 1, including generated declarations by their actual module origin. There are zero current warnings or errors. The independent receipt checker passed 71 bounded checks. See `VERIFICATION.json` for exact source/object/log bindings. No supplier library was rebuilt.

## Explicit remaining boundary

This is a source-germ result. It provides no full ExitData, ambient fixed-sheet parametrization, local inverse reparametrization package, geometric clearing, embedded Whitney disk, geometric dual, Whitney move, DET, infinite Casson control, actual handle cancellation or same-W product. The full original theorem remains incomplete. Alpha's whole-disk equality and beta's original lower-edge equality are visible composition premises; no successful boundary-germ conclusion is an input.
