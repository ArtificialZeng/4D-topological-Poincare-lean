# Stage 2: original index-two comparison and three-equator pieces

Author: Codex. Source: the original Lashof handle-comparison chain already
used by OriginalOneHandleComparison, now instantiated on the literal index-two
core/entire attaching set. Official Lean 4.35, author-verified candidate.

## Actual original index-two result

`LashofOriginalTwoHandleComparison.exists_original_relative_comparison`
works for arbitrary simplicial K, the original Space = Plane × Plane with its
ordinary product norm, original core and entire original attaching set. Its
only inputs are the specified regular attaching family f₂, formal core family
φ₁, and the specified full attaching homotopy h₂ between their differentials.
It constructs f₁ restricting exactly to f₂, and a whole formal homotopy h₁
restricting exactly to h₂.h. There is no comparison, inverse, fibration, RLP,
carrier transport or extra compatibility hypothesis.

`twoAttaching_differential_homotopy_equivalence` first proves both inverse
homotopies on the original entire attaching carrier. It consumes Codex's
original hemisphere/equator comparisons and actual restriction fibration,
DeepSeek's original closed-cover geometry at 51a613e7, and the proved Kan
pullback comparison. `IsPullbackComparison` transports genuine strict-pullback
inverse data through actual IsPullback.isoPullback, checking the square via
the literal original restrictions and differential naturality. No model
category properness axiom or desired inverse is assumed.

The DS049 producer honestly retained union/intersection corner objects.
`NamedCoverPullback` fixes that exact remaining dependent-rewrite issue:
it quantifies the named corner sets and substitutes the proved equalities
before instantiating original restrictions. Proof irrelevance then supplies
the original subset-proof terms. Both original named regular/formal diagrams
are genuine pullbacks, with no leftover eqToIso cast premise. DS049 sources
were not modified or rebuilt.

## Three-equator inputs actually completed

`threeSubEquator_differential_homotopy_equivalence` proves the literal
subequator (first and second side coordinates both zero) is exactly the
disjoint union of the two original compact convex `(0,0,±1)×D¹` slices and
constructs both homotopies on that original carrier.

`threeSecondNegative_differential_homotopy_equivalence` and
`threeSecondPositive_differential_homotopy_equivalence` prove the original
three-equator semicircle×D¹ comparisons. The new generic geometry
`image_hemisphere_inter_kernel` proves the actual ambient stereographic
self-chart preserves an additional linear equation Lx=0 whenever Lv=0.
The full flattened carrier is literally `(flatDisk ∩ ker L)×closedBall 0 1`
in the original ambient vector space. Its compactness, convexity, centre,
image equality and source/target membership are proved. Actual original
regular/formal source-chart isomorphisms and differential naturality then
transport both compact-convex homotopies. At the concrete pole ±e₁ and
L=coordinate₀, the carrier equals the exact ThreeEquatorTargets definitions.
The formal model remains the original Three.Space throughout.

## Verification and remaining boundary

Eight mathematical source modules plus Stage2Audit compiled with zero
errors/warnings. The audit checks all 35 new public declarations: only
propext/Classical.choice/Quot.sound. Exact command, source digest and final
log for each module is in stage2-author-verification.json. Inherited
producers use their author receipts and were not repeatedly compiled.
The packet is not an independent review of itself.

DS050 owns the remaining original three-equator closed-cover geometry;
Codex owns the subsequent actual pullback assembly, using the already
compiled original second-half restriction fibrations (90fe7306). Neither
whole three-equator/three-handle comparison nor global smoothing, Casson
standardness, DET, or final Poincaré formalization is claimed in this stage.
