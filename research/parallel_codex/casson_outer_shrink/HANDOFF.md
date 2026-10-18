# Actual ambient compression of the complete retained outer torus

The original target remains the exact topological four-dimensional Poincare
theorem. This bundle discharges one concrete finite geometric prerequisite:
an ambient homeomorphism of the SAME S3 can send the ENTIRE original closed
retained solid torus into any open neighborhood of its original center circle.

Namespace: `Poincare4D.CassonOuterShrink`.

## Actual construction

`OuterTorusThickening.lean` constructs `thickOuter sign`, a closed embedding
of the original radius-three longitude circle times a complex closed disk
of radius `2*normalRadius`. Write `m=max(normalRadius,norm w)`. The actual
outer collar parameters are `(z,(normalRadius/m)*w)` at collar time
`m-normalRadius`. The latter lies in `[0,normalRadius]`, strictly within the
existing unit collar. For `norm w <= normalRadius`, this is precisely the
original outer marking, including its complete closed normal rim. Above the
rim, the normal lies on the original normal circle while the base moves
inward, so the point stays on the SAME parent boundary. The whole collar
avoids the actual attaching tube, and the existing parent-to-S3 embedding
therefore transports the entire enlarged torus into the original cancelled S3.

There is no assumed enlarged tube. Joint continuity, injectivity, boundary
membership, avoidance, and the whole original parameter formula are proved.
`normalRadius` is the original constant from `GlobalSelfPlumbing`.

`OuterTorusInterior.lean` uses actual angular coordinates and invariance of
domain in S3 to prove that every strict normal parameter is ambient-interior.
Consequently every frontier point has normal norm exactly `2*normalRadius`.
In particular, the original CLOSED torus lies in that ambient interior.

`ActualOuterShrink.lean` uses the previously proved real radial homeomorphism
with inner radius `normalRadius` and fixed outer radius `3*normalRadius/2`.
It proves preservation of the larger normal disk and fixes the entire
frontier of the enlarged torus. The existing closed-embedding extension by
identity constructs a genuine ambient `H : S3 ≃ₜ S3`. Its exact formula is

```
H (finiteOuter sign (z,w)) = finiteOuter sign (z,k*w),  0 < k <= 1.
```

The normal parameter ranges over its ENTIRE original closed disk. There is
no angular twist, no reduction to the center circle, and no abstract pair
homeomorphism supplied as an input. The entire exterior of the enlarged
torus's interior is fixed.

`OuterShrinkNeighborhood.lean` uses the compact longitude circle and the
tube lemma to select a single positive k for any open V containing the
original center circle. Its terminal theorem
`exists_actual_outer_shrink_into_open` provides actual H, whole image
containment in V, pointwise fixation of the center circle, and the same
exterior fixation.

## Immediate consumer and remaining obligations

Once a coherent ambient neighborhood of the original spanning disk is
constructed, take its open image as V. This theorem puts the entire original
retained torus there. The independently proved `finiteOuter_original_mark`
and `finiteOuter_original_corrected_mark` retain its original finite filling
and all normal parameters.

This bundle does not construct that global disk neighborhood. It does not
assert that H fixes the entire spanning disk or that every small torus in a
disk neighborhood has a prescribed framing. The remaining pair/marking
comparison must be proved, and an eventual boundary map must genuinely
extend across the ball when used in the four-dimensional handle. No Casson
standardness, DET, proper five-dimensional product, or original endpoint is
claimed.

## Verification

The author final gate completed exit 0 in session 29535: four fresh whole
sources, all 20 public declarations, zero source diagnostics/warnings, and
only the three standard axioms. All 54,768 tracked input hashes remained
unchanged across the run. The compiled inventory produced no extra public
declarations. `verify.py` performs a fresh four-source
build, enumerates compiled public declarations, queries all their axioms,
and tracks real import headers and exact selected old objects/sidecars using
the independently accepted A7 cache provenance. It excludes all preliminary
objects from this bundle. Read `evidence/verification.json` for the final
author-gate result; an independent semantic review is a separate obligation.

Sources are frozen by `source-freeze.json`; do not modify them during a gate
or independent review. This verifies the new bundle against the recorded
previous caches, not a rebuild of every old dependency or the full original
Poincare theorem.
