# Next genuine Whitney framing producer

Status: bounded source/specification audit, 2026-10-22. No Lean source changed or compiled. This document is a proposed next contract, not a proof or dispatch. The complete original theorem remains incomplete.

## Decision

The scalar obstruction, its additivity, and the full-frontier extension criterion already exist. The next missing result is an **actual local boundary twist of the disk**, with its newly created disk–sheet intersection recorded. Do not dispatch another coordinate-loop wrapper.

There are two independent first leaves suitable for separate authors: (BT1) a finite Euclidean boundary-twist model with an exact intersection ledger; (BT2) a simultaneous local chart for the ORIGINAL disk collar and its ORIGINAL sheet at an interior arc point. Their common consumer is a supported modification of that original disk, followed by a comparison of its actual prescribed normal section. BT1 does not require completion of DET or Casson standardness. Neither leaf alone proves framing correction.

Three acceptance hazards must be made explicit before freezing a target:

1. A boundary twist changes the disk's inward derivative along the chosen boundary arc. It cannot retain the old open complete-boundary germ `W.collar` in `ProtectedGenericDisk`. It keeps the boundary curve pointwise but must construct the modified collar data (or a new smaller honest packet).
2. An interior twist preserves the boundary germ but changes twisting by two and adds a self-double point; it is a cusp homotopy, not a regular homotopy. It cannot remove odd twisting by itself.
3. `WholeBoundarySection` specifies the two middle arc formulas but does not constrain the full corner interpolation homotopy class. Its concrete producer does construct that class. A future `∃ theta, winding = 0` must retain that actual producer or an explicit entire-frontier homotopy comparison: freely changing theta on a corner interval is not a geometric correction.

## Existing exact consumers and suppliers

All file paths below are absolute in SOURCE_PINS.json; prefixes CD/C1/C3 denote their existing worktrees.

- **Actual complete-frontier integer**: namespace `Poincare4D.ActualWholeBoundaryInteger`, CD `actual_whole_boundary_integer/source/WholeBoundaryIntegerTarget.lean:36,44,57`, `WholeBoundaryIntegerCore.lean:21,47`.
  `HasWholeFrontierExtension B theta` requires a continuous nonzero section of the literal `DiskNormalQuotient B.beta z` over every `z : complexLens`, agreeing with `Quotient.mk (theta.lift p)` at every physical `p : Frontier`.
  `WholeBoundaryIntegerData B e he theta` contains the actual sigma, its full-circle value equality, actual normal coordinates and integer, and
  `HasWholeFrontierExtension B theta ↔ integer.winding.value = 0`.
  Author receipt `91e942098` / existing independent review `f615aeaf2`; ALL28 std3. This audit did not rebuild it.
- **Actual paired signs**: namespace `Poincare4D.ActualCoorientedBoundaryPair`, CD `actual_cooriented_boundary_pair/source/CoorientedBoundaryConsumer.lean:38,74`.
  `whole_frontier_integer_of_cooriented_pair` consumes the actual endpoint index sum zero and returns an actual full-boundary section plus integer data. `original_AD_cooriented_whole_boundary_integer` begins with the original `TubeArcData A` and actual filling `D`. This proves neither integer zero nor a geometric twist.
  Author `78429752c3dde3feeed55fe6fad37b147a353fba`, ALL16 std3.
- **Do not reimplement additivity**: namespace `Poincare4D.ActualWindingTwistAdditivity`, CD `actual_winding_twist_additivity/source/LoopMultiplication.lean:27,50`:
  `integerWinding_loopProduct c1 c2` and `integerWinding_coordinate_twist c n`.
  `BoundaryCoordinateTwist.lean:89` proves `twistedBoundarySection_extension_iff`, but it changes sigma on the SAME disk; this is deliberately not a geometric disk move.
  Author `2bc9ab853d2844664597a6d8ed23ff085cd5911f`, ALL24 std3.
- **Literal source geometry to preserve**: namespace `Poincare4D.SameRichCollarGenericDisk`, C1 `same_rich_collar_generic_disk/source/SameRichTarget.lean:68–115`.
  `ProtectedGenericDisk C F N` has `beta`, native smooth/rank/interior conditions, transverse finite self-pairs, no triples, actual isolated double-point packet, boundary cleanliness, and `eq_open` on an open set containing the ENTIRE frontier. Its `left` and `right` fields give the original curves pointwise. The twist must not pretend to satisfy the old `eq_open` while changing its derivative.
- **Keep the actual canonical representative**: namespace `Poincare4D.ActualWholeWhitneyBoundarySection`, C3 `actual_whole_whitney_boundary_section/source/WholeBoundarySectionFinal.lean:133,168,197`.
  `frontierNativeCurve E eps` pastes the actual lower/upper curves. `actualFrontierLift B eps p` is the actual transported complete-frontier lift. The existing proof of `actualWholeBoundarySectionTarget_holds` constructs its witness from this lift. Retain an equality to this lift (or an everywhere nonzero quotient homotopy to it), not only the weaker middle-edge fields.

## BT1: finite geometric model — exact first author contract

Use the actual Euclidean model `R4 := ℝ × ℝ × ℝ × ℝ` (or the already supplied linear equivalent `ℂ × ℂ`; pin the coordinate order). Set

- `R := [-2,2] × [0,2]`, `P := (-1,1) × [0,1)` relative to R;
- `f0(x,y) := (x,0,y,0)`; the fixed sheet is `a(u,v) := (u,v,0,0)`;
- `normalProjection(v) := (v3,v4)`.

For each direction `eps ∈ {1,-1}`, construct a genuinely smooth map `f : ℝ² → R4`, with all the following proved, not assumed:

1. `ContDiff ℝ ∞ f`; the derivative is injective on R; `Set.InjOn f R`.
2. `f(x,0) = f0(x,0)` for the full bottom edge. There is an open neighborhood of the other three edges, and of both bottom endpoints, on which `f = f0`. The closed support of the modification on R is contained in a compact relative patch strictly smaller than P. This relative support is allowed to meet the bottom edge: it changes the inward derivative there even though the value is fixed.
3. The inward normal component
   `v(x) := D(normalProjection ∘ f)(x,0)(0,1)`
   is nonzero on the bottom edge, equals `(1,0)` outside the central interval, and its based closed loop has degree eps. The quotient loop must be explicitly parametrized; no asserted winding output as an input. Use the existing `integerWinding`, with the orientation/conversion calculation written out.
4. Exactly one point `p ∈ (-1,1) × (0,1)` is added to the sheet intersection:
   `{z ∈ R | normalProjection(f z)=0} = ([-2,2]×{0}) ∪ {p}`.
   `D(normalProjection ∘ f)(p)` is bijective. Record the actual determinant sign and prove its relationship to the chosen loop direction in the pinned coordinate convention. Do not guess its sign from a picture.
5. The actual sheet parameter of this new intersection is `(f(p).1,f(p).2)`. Give pointwise equality with `a` at that parameter and prove there are no other new intersections or self-pairs in this model.
6. Supply a continuous homotopy from f0 to f, pointwise fixed on the source boundary and outside the supporting patch. Do not demand every intermediate map be immersed or clean unless that stronger statement is actually proved.

This is a geometric local model, not an ambient diffeomorphism preserving the fixed sheet: such a diffeomorphism would preserve its incidence set and could not create the required point. It is also not the previous finger-birth model, which creates a pair and has different boundary data.

**Immediate consumer:** paste f in the BT2 original chart, leaving the original beta unchanged elsewhere. Conditions 1,2 supply native smooth/rank/gluing and preserve the original endpoints/corners; 4,5 supply the new actual disk–sheet intersection ledger. This first task does not silently claim the native full-frontier integer comparison; BT4 below is still required.

## BT2: original local room, independently provable

Start from the actual `A,E,W,B` telescope above and a parameter t strictly inside the lower middle arc, away from both endpoint rooms. Use the actual lower sheet `normalSlice O T a` and the SAME beta. Prove the existence of smaller source/target rooms and a smooth local target chart with inverse such that, with its two explicit source parametrizations:

- the actual lower sheet is exactly `(u,v,0,0)`;
- the actual beta collar is exactly `(x,0,y,0)` on the half-room (the actual disk side is y ≥ 0);
- `y=0` is the SAME original lower arc, pointwise, not a relabeled circle;
- closures of the chosen support rooms fit in the actual collar/tube domains and avoid both original corners;
- the chosen target room meets no other part of the same disk or the named protected sheets/curves, apart from the designated lower sheet and collar.

The rank/clean-intersection inputs are available in `RichBoundaryGeometry W` and the SAME beta/collar equality. `B.boundary_clean`, compactness and the existing embedded K support exclusion of other parts of beta. Exclusion of additional sheets must be obtained from the actual named arc-cleanliness data; if an original input does not provide it, expose precisely that missing geometric condition rather than infer it from simple connectivity. A generic room can first take this explicit exclusion as input, while its original-A producer is separately tracked.

This is a local clean-intersection chart for two surfaces meeting along a curve (tangent intersection dimension one), NOT the existing transverse point/meridian normal form. Do not reuse the latter with an invalid dimension count. No whole prescribed-radius tube is claimed.

## BT3–BT5: actual missing consumer chain

### BT3: supported original disk modification

Consume BT1 and BT2 to produce betaPrime on the SAME source lens. It agrees with beta off the selected patch and on the entire boundary pointwise, remains a native immersion, preserves the existing finite self-pair and no-triple data if support exclusion holds, and adds exactly one transverse intersection with the chosen original sheet. Keep explicit forward maps of old intersection pairs plus the new labeled pair of disk/sheet parameters.

Return a NEW collar germ near the selected arc. Keep the old collar and corner formulas on their disjoint protected rooms. Do not return `ProtectedGenericDisk W.collar F N` with the old W; if reconstructing `OpenTwoMatchedEdges` requires replacing the actual ribbon normal, construct that data, including the modified interval normal and its endpoint matching. The inherited boundary-curve and original point labels are unchanged.

The generic-disk record tracks SELF intersections; it does not by itself store disk–sheet intersection points. A narrowly scoped `BoundaryTwistIntersectionLedger` is needed here. Its fields should be literal sets of parameter pairs and tangent-span/bijective derivative equations, not an opaque `intersectionCount = old+1`.

### BT4: actual integer comparison

For the OLD produced canonical theta and the NEW prescribed thetaPrime, prove a comparison of their literal normal quotient bundles/coordinates over the same source, giving a relative winding change of one with its correct sign. These quotient bundles differ because beta changed. The existing scalar additivity theorem alone cannot compare them.

Keep orientation conventions explicit: arbitrary real-linear normal trivializations may reverse the signed integer. Either transport one oriented choice through the explicit model gluing, or prove the final zero criterion invariant under the comparison. Do not equate two independently chosen signed windings without an orientation calculation. The complete corner class is kept fixed throughout; thetaPrime must satisfy the true sheet prescription along the twisted arc, not be chosen by scalar multiplication to force zero.

### BT5: finite framing correction, with cost

Iterate the two directions in disjoint sufficiently small actual boundary subrooms until the actual prescribed integer becomes zero. Feed the resulting `WholeBoundaryIntegerData.whole_extension_iff` the proven zero. The output is a **framed immersed Whitney disk with a ledger of newly introduced sheet intersections**, not a clean embedded Whitney disk. DET/tower construction must subsequently address those new intersections. A Whitney move on this disk cannot yet be used to claim clean geometric 2/3 cancellation.

## Alternative interior correction

An interior cusp/twist is useful after parity is handled: it preserves the old full boundary germ, creates one signed transverse self-double point and changes the relative obstruction by two with the corresponding sign. It requires an actual replacement `ProtectedGenericDisk` and updated isolated-double-point packet. It must not be called an all-time regular homotopy. It is an alternative real geometric leaf, but cannot replace BT1 for arbitrary odd obstruction. Source contractibility does not prove the original prescribed obstruction vanishes.

## Published correspondence

- Freedman, *The topology of four-dimensional manifolds* (1982), printed p. 437, local `research/sources/freedman1982.txt:3322–3354`: the strong Whitney disk needs the particular boundary section to extend; its integer obstruction is distinct from existence of some free normal frame. This is the existing whole-boundary integer consumer.
- Schneiderman, *Introduction to Whitney Towers*, §1.5, pp. 6–7; §2.2, Fig. 28–29, pp. 25–26; §1.7, pp. 7–8: https://people.mpim-bonn.mpg.de/teichner/Math/ewExternalFiles/Intro-to-Whitney-towers-Notes.pdf . Boundary twisting adds one disk–sheet intersection and changes twisting by ±1. Interior cusp modification adds a signed self-intersection and changes twisting by ∓2. New intersections remain relevant when making a Whitney move. The finite-coordinate contract above is our proposed formalization of those local moves, not a formula supplied in that reference.
- The older DET-book URL cited by the project was inaccessible through the browser in this audit; it was not treated as newly verified evidence.

## Scope boundary and acceptance

Freeze finite raw Target first, with a concrete Euclidean witness test; no vacuous domain or an assumed successful twist. The mathematical author may choose explicit bump formulas or a relative geometric construction, but must prove the incidence and winding identities. Compile only the new owned modules and exact original consumer; audit std3 and generated/private declarations as usual. Existing receipts remain accepted; no full-library rebuild is requested.

This audit identifies a real missing geometric producer and a specification weakness at the weak section record boundary. It does not invalidate the already proved conditional extension theorem: that theorem is correct for any explicitly given section. It prevents misidentifying an arbitrary extendible section with the original Whitney prescription.

## Immediate dispatch decision

Recommend only **BT1 explicit half-strip geometry** to the next free proof author. This is one finite geometric target, not the entire BT1–BT5 chain. The author must first select and freeze the explicit coordinate formula and prove a nonvacuous instance; the literature inspected here contains the picture and move, not a ready-to-transcribe analytic formula. This note therefore does not certify an already checked Lean raw signature or promise that its stronger embedded-model convenience can be kept without adjustment. If the chosen construction creates self-pairs, replace the injectivity convenience with their exact finite transverse ledger and preserve the actual consumer; never hide them.

The ultimate ORIGINAL framing-zero contract cannot safely be frozen as merely `∃ theta : WholeBoundarySection B, ... = 0`. It needs a small **separate specification refinement**, without changing existing definitions: an equality of its input lift to `actualFrontierLift B eps`, or a full-frontier nonzero quotient homotopy to that lift. The concrete existing producer already supplies the former expression. Its corresponding output after the geometric twist must be tied to the modified actual collar and unchanged original corners. Closing only this refinement would not count as BT1 or as geometric progress.
