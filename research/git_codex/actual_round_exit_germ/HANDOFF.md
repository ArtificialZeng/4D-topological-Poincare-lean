# Round exit germ handoff

Status: AUTHOR_VERIFIED_EXACT_SOURCE_GERM. Exact proof/evidence commit: `5d8418130edfe6e690ffe5edecf9467fc90efd64`. This subsequent handoff records the actual existing commit; no self-referential SHA is used.

Import `RoundExitGermRaw` from this scope's objects in the inherited bounded environment. The namespace is `Poincare4D.ActualRoundExitGerm`.

Use `roundExitSourceTarget_holds` for the explicit noncorner source point, the positive half-speed circle-to-lower-edge parameter, and the formula on `|u|<pi/4`. Use `lower_exit_composition_germ alpha beta a hAlpha hLeft` for the actual `ExitData.boundary` trace orientation. Its only geometric inputs are alpha's equality with the original round formula on the whole closed disk and beta's original lower-edge equality on unitInterval. `lower_exit_composition_value` exposes the pointwise neighborhood formula.

Do not use `fun z => a (lowerExitTime z.re)` as an asserted immersion of a two-dimensional chart. It is only a convenient total representation of the real-axis trace. The true ambient sheet chart and full ExitData remain to be constructed by the next consumer.

Target001, Core002, Main002, Raw001, Audit001 all exit 0. Audit ALL 38 / standard three axioms / safety / zero warnings. Core001 and Main001 failed attempts and exact snapshots are retained. No existing supplier was rebuilt; no other writer's source was changed. Original full theorem remains incomplete.
