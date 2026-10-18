# Independent semantic review: original-puncture closed-margin transport

Verdict: the complete frozen 211-line source proves its stated transport result.
No semantic defect was found. This review does not accept a producer of arbitrary
input charts, a common bound for arbitrary families, prescribed whole holes, or
S2. The target authors are root and supported_avoidance; this reviewer did not
author the target. Previously accepted dependencies retain their original credit
and are not claimed freshly re-proved or independently re-reviewed here.

The reviewed source SHA-256 is
`90b9ea9f9c5216b1da106e2552ec005dd711610ef1de0302c681554775009ccd`.
Its original author FINAL is
`d123ebd80ddccefd0048c74749cb886b1523609662e2a3094d8deca521a1e34e`.
All 33 author-frozen regular artifacts were checked, then held fixed through the
independent run. The peer source is a verbatim copy.

## Actual mathematical argument

Write E4 = EuclideanSpace R (Fin 4), P0 = E4 minus {0}, and P = M minus {u 0}.
The original topology of M is retained. M is a Hausdorff topological space and
u:E4 -> M is an open embedding; no manifold, smooth/PL, compact-M or globally
proper-chart hypothesis is introduced. `punctureMap u hu` is exactly the
restriction of u to these punctures. Injectivity excludes the deleted point.
The full puncture map is an open embedding by restriction and codomain
restriction (source lines 19-36).

For any real R, the restriction to `{x:P0 | norm x <= R}` has range exactly
`Subtype.val ⁻¹' (u '' closedBall 0 R)` in P (lines 38-57). The reverse inclusion
uses the fact that a target point is not u 0, hence its preimage is not zero.
The original E4 closed ball is compact; continuity of u and Hausdorff M make its
image closed. Its relative preimage in P is therefore closed. Together with the
restricted embedding this proves a closed embedding. The punctured ball itself
is not asserted compact, nor is the whole open chart asserted proper.
Negative or zero R can give an empty source and cause no invalid division or
nonemptiness inference; the genuine calibration uses R=1.

`proper_transfer` (lines 59-66) factors an already proper f:Z->P0 whose entire
image has norm <= R through that bounded subtype. The actual Mathlib theorem
`isProperMap_of_comp_of_inj` proves this codomain-restricted map proper from
properness after the injective continuous subtype inclusion. The closed
embedding is proper, and composition gives the desired original-puncture map.
Properness of u on all of E4 is neither supplied nor used.

`locallyFinite_image_closedEmbedding` (lines 69-89) handles arbitrary sets and
arbitrary index types. Inside the range, the complement of the closed image of
an original neighborhood's complement gives an ambient neighborhood; any member
meeting it must meet the original neighborhood. Outside the closed range, its
open complement misses every image. `locallyFinite_transfer` (lines 91-106)
restricts the given family to the common bounded subtype and proves an exact
image equality using its bound. It does not use the false general assertion
that open embeddings preserve local finiteness.

The literal existing `RegularRayChart` has fields ray, F, openEmbedding,
properHalf, and axis. Its `HalfSpace k` is the whole set `{z | 0 <= z.1}`, with
unrestricted transverse Euclidean coordinates. `transportRegularRayChart`
(lines 110-123) composes both ray and F with the actual puncture map. Its
properHalf field calls `proper_transfer` on ALL original half-space points.
This is not an axis-only check. Its full-domain openEmbedding and original
axis equation are preserved. The center is F(1,0), so the center equality is
literal; the whole closed tube equals the image of the original tube by the
range-of-composition identity (lines 125-140).

For arbitrary index type iota, `transport_family_geometry` (lines 144-167)
takes the original charts, their tube local finiteness and pairwise
disjointness, and ONE bound R valid over every member's entire closed
half-space. It proves local finiteness and disjointness of the transported
whole closed tubes. Disjointness follows from punctureMap injectivity. No new
centers, modified input chart or index enumeration are substituted.

The nonvacuity fixture (lines 171-209) constructs a chart from the accepted
primitive exponential escape `(2 + exp s, z)` and inversion, at the actual
identity E4 chart. The first coordinate bounds the escape norm below by 1,
and `norm_inv4` proves the whole-half norm bound <=1. The target theorem
constructs its transport and establishes the same entire F, the same center,
and a nonempty full image containing F(1,0). There is no desired-chart,
properness or bound premise in this calibration. The reader also compiled
the actual transported seed's conversion to the literal Unit-index
`AnchoredFlatChartFamily` using the already existing single-chart API.

## Precise consumer boundary

The imported `RegularRayChart.tube` is the range of the closed-half restriction,
whereas `RegularRayChart.chartDomain` is the full range of F. The target proves
local finiteness for the former. The actual existing
`exists_rayTubeChartFamily_of_regular` accepts exactly the transported tube
disjointness and local finiteness. In contrast,
`RayTubeChartFamily.toAnchoredFlatChartFamily` additionally requires local
finiteness of the FULL chart domains (AnchoredTubeGeometry, lines 2210-2227;
FlatChartFamily's hUlf in TubeAssembly, lines 3806-3816).

Thus the target's half-space bound and tube-LF assumptions alone are not a
proof of an arbitrary-index AnchoredFlatChartFamily. If a downstream producer
actually supplies local finiteness of the full ranges and a common bound on
those full ranges, the already proved generic `locallyFinite_transfer` can
transport them too. That stronger input must be checked at its real producer;
it is not silently inserted into this source. Singleton anchoring is genuinely
available, and was compiled as a reader consumer. Whole prescribed holes and
the remaining S2 construction are outside this transport theorem.

## Independent formal evidence

Official Lean 4.35.0 compiled the full verbatim source once into an initially
empty peer object directory. It produced no diagnostics. The actual main
object SHA equals the author's, but acceptance is based on the peer's own
compilation and reader, not loading that author object.

The native audit enumerates stored module constants and independently checks
environment module ownership, with equality of the two 28-name sets. It does
not filter by the target namespace: the target-owned generated declaration
`Poincare4D.PunctureRaySeedPrimitive.invertedEscape.eq_1` is included. All 16
public and 12 internal/generated declarations pass no-own-axiom, no-unsafe,
no-partial, no-implemented_by checks and transitive axioms limited to propext,
Classical.choice and Quot.sound. There are no private declarations.

The first reader completed the native 28/28 audit but its final added consumer
had a reviewer-created field-dot/newline syntax error. Its input, full log and
failure receipt remain intact. `reader_02` only joins that field access, then
rechecks the SAME fresh object and all original controlled inputs before and
after. It passes with zero warning/error headers. The unchanged source was not
recompiled to address the reader typo; this is not an author mathematical
failure.

The actual loader has 5,593 modules: this one fresh target and 5,592 accepted
old modules selected exclusively through the frozen centered bank. Every old
source/main/native family and selected alias is bound to that bank. There are
33,526 old native-family files, 39,186 final controlled hashes and no overlap
with the separately rebuilt 277-reference set. Old dependencies were not
rebuilt. No live DeepSeek, development object or author target fallback occurs.
Root integration and any opposite-engineer acceptance remain separate.
