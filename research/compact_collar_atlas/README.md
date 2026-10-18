# Actual half-space collar charts (official stable Lean 4.35.0)

`CompactCollarAtlas.lean` consumes the independently audited actual Side E3 atlas, the explicit H1×E3→H4 homeomorphism/time strip, and the already proved actual inward collar homeomorphism. No desired whole-Space atlas is a parameter.

The actual target is `GlobalPlumbingInwardHeight.offCoreAndCollar negative`: the open complement of the image of the actual global core union the **entire** retained compact outer collar. `targetChart`, `targetChart_source`, `exists_targetChart`, and `chartedSpaceTarget` construct and cover this exact Q in its existing subspace topology. The normal coordinate is the actual time component of the actual collar inverse, and the other three coordinates are the actual Side chart.

`ambientChart` is an actual open partial homeomorphism from the original compact plumbing Space into EuclideanHalfSpace 4. Its source is exactly `collarToSpace '' (range(sideChartMap) × Time)`; the union of all these sources is proved equal to Q. No portion of the core or retained collar is silently included.

Exact whole-product coordinate formulas are proved: normal at collar(p,t) is t; tangential coordinates are the actual E3 Side chart of p. For every q in Q, normal is `inverseTime q = 1 - height q`, using the already proved inverse of the original inward homotopy, not an assumed coordinate value.

Formalization is research-only. The frozen 135 main modules, original reference, and rc3 snapshot were not edited. Covering the remaining compact-space core/interior/retained-collar/corner regions and assembling their charts is a separate obligation; this file makes no whole compact manifold-with-boundary, smoothness, framing, or infinite-tower conclusion.

Validation: actual official Lean 4.35.0 source check with output olean exited 0 and produced an empty diagnostic log. All 24 public/type/class-constructor axiom queries passed without warnings, using only propext, Classical.choice, Quot.sound. Five source/dependency hashes were unchanged. Exact hash, names, and results are in verification.json.
