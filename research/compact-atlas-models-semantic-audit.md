# Compact atlas models: independent semantic audit

PASS for three frozen research sources, with no source edits and no edits to the frozen main 135-source collection. Evidence is in `research/compact_atlas_models_semantic/verification.json`; the independent executable `run_review.py` records source checks, every public axiom query, and before/after hashes.

| Module | Frozen SHA256 | Independent public queries |
|---|---|---:|
| InteriorHalfSpace | `b46c0581809c03c3b6277b14a4810f09a94f7469184a4734d86c7504f1a3f1e7` | 34 |
| CornerHalfSpace | `7e0a226394f6c9e73ae0a5bc1649b1c550f1d4c29db7a63b31d447693d10161d` | 16 |
| CompactPlumbingCover | `15aceeca8ce87893116e96bfdd9a04cb78f49154cd0bf04b49d020a2843e1632` | 2 |

All six independent official Lean 4.35.0 runs (three full-source checks and three full-source-plus-axiom-query checks) exited 0 with zero warnings. Every axiom is among `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` occurs. Eleven source/dependency hashes stayed unchanged.

## InteriorHalfSpace

The Euclidean splitting is an actual continuous linear equivalence, using coordinate zero and `Fin.tail`, with literal `Fin.cons` inverse. The normal real coordinate is sent through the actual exponential homeomorphism onto the positive half-line, with logarithm inverse and continuity on its strictly positive domain. Composing this with the independently constructed H1×E3→H4 homeomorphism is therefore a genuine E4 open embedding onto the full strict interior of H4. Exact normal/tangential coordinate formulas and the full range identity are proved.

The model chart has full Euclidean source. Composing an actual E4 chart with it leaves that chart's source unchanged and makes the normal coordinate strictly positive. The final ambient charts use the existing actual intrinsic-interior charts and the already proved open interior inclusion. Their sources remain precisely the ranges of the existing physical chart maps, and their union is exactly the actual `interiorSet`. No entire compact-Space charted structure is an input, and no boundary point is silently covered by this interior family.

## CornerHalfSpace

The model change is a genuine homeomorphism from the previously built upper-half-plane times two real phase parameters to EuclideanHalfSpace 4: it places half-plane height in coordinate zero and the other three values in the tangential coordinates. Its inverse is explicit and both directions are continuous. An actual open coordinate domain and the already proved actual outer-corner open embedding give ambient open partial homeomorphisms in the original compact quotient.

The boundary calculation uses the actual outside representative and the previously proved actual norm formulas: base norm is 3 minus its nonnegative deficit, and normal norm is r minus its nonnegative deficit. Membership in the designated physical `boundarySet` is consequently equivalent to at least one deficit being zero. The proved quadrant-squaring inverse identities identify that union of the two physical faces with zero height in the half-plane, hence with coordinate zero in standard H4. Both directions of `outerCornerChart_normal_zero_iff` are therefore actual pointwise statements; they do not assume a manifold-with-boundary structure or a desired boundary identification. Arbitrary phase centres cover every point of the outer marking at base norm 3 and normal norm r.

This module consumes the already constructed physical corner chart. It does not infer local openness merely from the model squaring, nor call a closed quadrant corner an open subset of E4. It makes no differentiability or framing assertion about the squaring model.

## CompactPlumbingCover

`boundary_cases` first separates membership in the **entire closed old collar range**. In the collar branch it recovers a genuine outside representative from the actual collar parametrization. The exact old-collar criterion forces base norm at least 2. Since the point lies in the actual physical boundary, the outside predicate and the two closed disk norm bounds force base norm 3 or normal norm r. Equality at base radius 2 remains in this branch, so the retained collar's inner face is not omitted. The complementary branch is precisely Side by definition.

`space_cases` then separates the existing actual intrinsic interior from its defined boundary complement and applies that proven boundary classification. It covers every actual quotient point; it has no atlas, coverage, generator neighbourhood, or desired manifold structure as an input. The use of physical `boundarySet` here is the existing intrinsic set definition, not a circular appeal to a yet-unassembled global standard-half-space atlas.

## Scope of the combination

These are verified actual chart families and exact quotient classification. Together with the actual Q collar charts and both retained single-face chart families, they provide concrete pieces for the proposed final chart assembly. This audit does not itself claim that those pieces have already been assembled into an atlas on the whole compact plumbing Space. It also does not establish smooth transitions, framing, an infinite tower manifold, or Casson-handle standardness.
