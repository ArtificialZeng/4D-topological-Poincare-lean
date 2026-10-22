# First real continuation: SAME-D′ middle coefficient germs

Status: **SPECIFICATION COMPILED, NOT PROVED**. Official435 `MiddleGermNextTarget-001` exited 0 with no warnings. C4's sealed partial packet is `499a2394c32ee41b97449e50cd46f808c63be6ed`. This diagnosis does not re-audit ALL65 or change any C4 mathematics.

## Exact first gap

`ActualMiddleSmooth.middleNative_smooth` proves an actual smooth native curve over `edgeBase E side t`. `LiteralAnchorValues.prescribed_middle_anchor` identifies the original transported prescription with that vector on the retained middle interval. Neither theorem says its coefficient is smooth in the SAME supplied moving `D'.coordinates` as physical time varies.

`MovingCornerCoefficients.originalCoefficient_disk_value` gives the exact disk-coordinate equality. However, the upstream `originalCoefficient_contMDiffAt` accepts a smooth native section over the WHOLE two-dimensional source. It cannot simply be applied to a one-dimensional native curve or to an arbitrary off-edge tangent cast. This is the first missing interface, not a need to redo native middle geometry.

## Frozen minimal consumers

The NEW namespace is `Poincare4D.ActualMiddleGermNextSpec`.

- `edgeSource side t` is the literal polynomial complex source: `(t,0)` or `(t,t(1−t))`, through the original `planeCoordinates.symm`.
- `middleCurveCoefficient E d hd C sign side t` reads the real native `middleNative` at that exact source point in the GIVEN `C`; only on the actual curve is smoothness asserted.
- `middleStripCoefficient ... z` is **only scalar extension**: the previous coefficient evaluated at `(planeCoordinates z).1`.
- `middleCurveCoefficientTarget` proves smoothness on `0<t<1`, plus exact equality with `prescribedCoefficient G D' (physicalEdge side t)` on the closed retained middle interval.
- `middleScalarStripTarget` produces actual open complex-source scalar strips containing both closed middle arcs, smoothness there, and the same prescribed values.
- `allAnchorCoefficientGermTarget` is the exact remaining input to existing relative approximation: ONE open neighborhood of all prescribed anchors and ONE smooth scalar function equal to their literal coefficient values. It is an output to prove, not a raw premise.

The original telescope `B/B'/theta/room/G/e/he/D'` is retained. No smoothness of `e` or `circleFrontier`, favorable frame, successful middle germ, desired extension or winding-zero input is added. Target compilation is not proof of these propositions.

## Executable local route

1. Use actual `WholeBoundarySectionFinal.beta_edge_value` and `G.boundary_value` to prove `B'.beta(edgeSource side t)=edgeBase E side t` for every `0<t<1`. First restrict to `t∈[0,1]` as a genuine `unitInterval`; the equality then holds on an OPEN neighborhood in real t. This justifies smooth transport along the curve, including its moving base. No claim is made about off-edge native transport.
2. Prove a generic coefficient-ALONG-CURVE lemma: for a smooth source curve `c(t)` in `C.room.omega` and a genuinely native smooth vector curve over `d(c(t))`, compose the actual native pullback lift, `nativeQuotient_contMDiff`, and `C.smooth.1` forward coordinate map. In actual pullback charts, `Bundle.contMDiffAt_totalSpace` uses the smooth source curve and the same native tangent fiber coordinates. Its scalar second component is precisely the basis coefficient. This is a small source-dimension generalization of `originalCoefficient_contMDiffAt`, not a new bundle or frame.
3. Apply it to the fixed GIVEN `D'.coordinates` and the actual middle native curve from step 1. Use `coordinate_restrict`/`originalCoefficient_disk_value` and `prescribed_middle_anchor` to prove equality with the literal given disk coordinates. Retain lower and upper separately.
4. Extend only that scalar function by physical time projection: `g_side(z)=f_side((planeCoordinates z).1)`. Polynomial smoothness gives the open strip `0<Re_physical(z)<1`. On its own actual branch it has the desired values. Do not claim that a native vector was transported smoothly to an unrelated off-edge point.

## Four-piece anchor gluing: no difficult overlap condition

The original anchor set is the union of FOUR closed groups in the physical frontier:

- zero-corner group `t≤ρ/8`, including both incident branches and the common vertex;
- one-corner group `1−ρ/8≤t`, likewise both branches;
- lower middle group `ρ≤t≤1−ρ`;
- upper middle group on the same closed interval; here `ρ=endpointRoom E>0` and `ρ≤1/4`.

The two middle graphs are disjoint because `t(1−t)>0` there; the corner and middle time bands have strict gaps. Hence one does NOT need scalar equality on overlaps or a new native gluing construction. Use the existing ONE zero-corner coefficient function, ONE one-corner function and the two scalar strip functions.

Concrete disjoint source windows can be selected before intersecting smoothness neighborhoods:

- zero: physical x `<ρ/4`;
- one: physical x `>1−ρ/4`;
- both middles: `ρ/2<x<1−ρ/2`;
- lower middle additionally `y<x(1−x)/3`;
- upper middle additionally `2*x(1−x)/3<y`.

These four windows are open and pairwise disjoint and contain their respective closed anchor groups. Intersect the two corner windows with actual smooth neighborhoods supplied by the already proved corner `ContMDiffAt` germs. `contMDiffAt_iff_contMDiffOn_nhds` supplies such neighborhoods; take unions/finite compact subcovers for the SAME fixed corner function. Intersect the middle windows with the scalar smooth strip.

Define `g` by four cases on these disjoint OPEN rooms (zero junk outside their union). At any point of the union, a whole neighborhood uses one fixed smooth branch, so `ContMDiffAt.congr_of_eventuallyEq` proves smoothness. All anchors are covered, and exact values follow from the existing corner consumers and the new middle consumer. A partition of unity is also possible but unnecessary.

## Concrete downstream completion, still not claimed here

The original `Frontier` coefficient continuous extension and uniform positive margin are already proved. Its image of the closed prescribed-anchor subset is closed by the actual closed embedding. Apply the existing `smooth_relative_approximation` to this closed subset, the PRODUCED open germ and the PRODUCED continuous extension, with a tolerance below the actual margin.

Reconstruct the native section in the SAME `D'.coordinates.frame` using the approximated complex coefficient. Genuine scalar multiplication/addition in the native pullback gives smoothness. Shrink to the actual open room where this quotient coefficient is nonzero; it contains the entire frontier by closeness. The same-fiber linear homotopy of quotient classes is nonzero by the uniform margin and fixed on anchors by exact coefficient equality and actual linear-coordinate injectivity.

This gives a route to the original `smoothPrescribedBoundaryGermTarget`, which remains unproved in the sealed partial packet. Even that target gives a nonzero germ near the boundary, not a nowhere-zero section on the whole disk, zero framing, embedding or DET.

`TASK.md` gives the bounded continuation contract. `SOURCE_PINS.json` binds six directly used C4 partial APIs without repeating their audit. No C4 write, model call, recompilation of suppliers or Git/index operation occurred.
