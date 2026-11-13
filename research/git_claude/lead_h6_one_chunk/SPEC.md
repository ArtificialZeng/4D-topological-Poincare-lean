# SPEC — §10 H6: one exchanged chunk as an intrinsic topological chunk

LEAD-CL-H6-CHUNK, 2026-11-13. Design author: Claude (Fable 5.2), under the lead.

**The original theorem `poincare_4d_topological` is INCOMPLETE.** This file specifies an interface and frozen
statements. It claims no existence of any chunk, handle structure, product or itinerary for Freedman's cobordism.

`F:n` is line n of the local Freedman text (`freedman1982.txt`); printed pages are given beside it. `W U` is
`CappedCylinder (U : Set P)`, which is `(P × [0,1)) ∪ (U × {1})` inside `P × unitInterval`. Lean names are in
`Poincare4D.Section10H6` unless a namespace is written. Sources: `source/TopChunkTarget.lean`,
`source/OneChunkTarget.lean` (both frozen), `source/ChunkTrajectoryBridge.lean` (a proof).

## 1. What the source says, and what it forces

- p.451, F:3891–3893. After the Whitney isotopy the three-handles of B_i and B_(i+1) are off the two-handles, and
  the chunks are exchanged: Z_i = (z_i − moved three-handles) ∪ (moved handles of the next block, upside down).
- p.451, F:3894–3896. Z_i "is only a topological manifold". So the chunk has no smooth structure to inherit.
- p.451, F:3896–3901. Z_i has a cancelling 2/3 handle structure whose spheres meet in "δ_kj standard transverse
  points", and the Morse cancellation lemma is applied in the topological category.
- p.451, F:3902–3904. The global product follows the chunk products, "never through more than two".
- p.443–444, F:3584–3611. Vertical boundaries are (3-manifold) × interval; slabs are relative collars; Spec 0 says
  the diagram gives exact incidence; Spec 2 says regions with vertical sides have a product structure there and
  well-defined upper and lower boundary parts.
- p.435, F:3271–3275. The product must extend the given product structure on the side.

Three consequences shape the design.

1. **No smooth inclusion.** Requiring one at H6 would change the theorem (rows survey, finding 6). The compiled
   corner obstruction (`lead_triad_one_pair`) shows that even before the move a smooth immersive characteristic
   three-cell is impossible at a foot/free-face corner attached inside a two-handle's free face. The interface
   below asks only for topological embeddings, so that obstruction does not apply to it. Its local model
   `(u,v,z) ↦ (uv, u−v, z)` is a topological embedding of the quadrant.
2. **A bare carrier and face record is not a certificate.** `RelTriad` has sets, compactness and a side chart.
   It does not say the carrier is a manifold or that faces are collared. `TopCertificate` adds exactly that.
3. **"Standard transverse point" must be read at tube level.** A sphere-level chart (R3's
   `StandardTransversePointR2`) does not relate the two handles' tube coordinates. Passing from sphere level to
   tube level for arbitrary flat tubes in a topological four-manifold needs uniqueness of normal bundles in
   dimension four, which is itself deep. Freedman's situation avoids this because the isotopy is the identity near
   the kept point, where everything is still smooth. The presentation below therefore states the crossing in tube
   coordinates, and the passage from R3's `delta` field to it is a named open leaf (PROOF_DAG, leaf N1).

## 2. The intrinsic chunk: `RelTriad U` + `TopCertificate`

The marked sets are the existing `Section10Skeleton.RelTriad U`, unchanged, so that the output type is R3's own
`TriadProductR3`. Its fields and their source:

| Field | Meaning | Freedman |
|---|---|---|
| `carrier`, `compact` | compact chunk inside the SAME `W U` | p.451 F:3893–3894 |
| `lower`, `upper` | ∂⁻ and ∂⁺ | p.443 F:3564–3567; Spec 2 F:3611–3613 |
| `side`, `edge = side ∩ lower`, `side_chart : side ≃ₜ edge × I` | vertical boundary with its given product | F:3584; Spec 1–2 F:3610–3613; Thm 10.3 F:3275 |
| `boundary = lower ∪ side ∪ upper` | the three faces exhaust the boundary | Spec 2 F:3611–3613 |

`TopCertificate Z` (new, purely topological):

| Field | Statement | Freedman |
|---|---|---|
| `closed_embedding` | `Subtype.val : Z.carrier → W U` is a closed embedding | chunk is a closed piece of W, F:3564, F:3893 |
| `ends_disjoint` | lower and upper are disjoint | Spec 2 F:3611–3613 |
| `manifold` | every point has a chart to `Half5 = ℝ⁴ × [0,∞)` whose boundary points are exactly the points of `Z.boundary` | "compact h-cobordism … topological manifold", F:3894 |
| `lower_manifold`, `upper_manifold` | off the side, the end faces are locally `ℝ⁴` | ∂±Z_i are four-manifolds, F:3564–3567, F:3894 |
| `edge_manifold` | the edge is locally `ℝ³` | "(3-manifold) × interval", F:3584 |
| `lowerCollar`, `upperCollar`, `sideCollar : FaceCollar` | embeddings `F × [0,1] → carrier`, identity at 0, meeting `F` only at 0, with open half-open image | slabs are relative collars, F:3587–3592; flat handles, p.438 F:3360 |
| `lower_collar_side`, `upper_collar_side`, `side_collar_lower`, `side_collar_upper` | neat corners: end collars run along the side and the side collar along the ends | Spec 2 F:3611–3613 |

Why the face fields are not redundant: `lower × ℝ` being a manifold does not make `lower` a manifold (manifold
factors). The cancellation argument uses that the lower face is a four-manifold near the attaching regions.

Dimension five is carried by the model `Half5`. The model is the product model already used by the one-triad
contract R3. Corners are boundary points in the topological category, so one half-space model suffices.

## 3. The cancelling presentation: `CancellingPresentation Z`

A topological 2/3-handle presentation on a marked collar of the lower face. All maps go into the SAME `W U`.

| Field | Statement | Freedman |
|---|---|---|
| `baseMap`, `base_embedding`, `base_lower` | collar `lower × I → W U` of the lower face, identity at time 0 | relative handle structure on (Z_i, ∂⁻Z_i), F:3896 |
| `base_side`, `base_side_iff` | on the side the collar IS the prescribed side chart, and its side lines are exactly the lines over the edge | Thm 10.3 F:3275; Spec 2 |
| `two`, `three`, `matching : Fin three ≃ Fin two` | the handles and the δ matching | "δ_kj", F:3899 |
| `cell2`, `cell3` with embeddings | characteristic maps of `Handle 2 = D²×D³`, `Handle 3 = D³×D²`, jointly embedded | "2- and 3-handle body structure", F:3896 |
| `carrier_eq` | carrier = collar ∪ two-handles ∪ three-handles | F:3893, F:3896 |
| `cell2_base`, `foot2`, `cell3_base`, `foot3` | a handle meets the collar only in its foot, on the top level, away from the side; three-feet lie in collar top ∪ two-handles | handle attachment; side product untouched, F:3275 |
| `across`, `along`, `crossing` | the attaching tube of three-handle k runs once over two-handle `matching k` as (core disk) × (patch of the belt sphere) | "standard transverse points", F:3899–3900 |
| `acrossCo`, `alongCo`, `*_cover`, `*_seam`, `*_glue` | each patch has a complementary disk in the sphere, glued along the identity of the boundary circle (explicit tameness, so no Schoenflies theorem is needed) | flat handles with product coordinates, p.438 F:3360; F:3884 |
| `crossing_only` | no other contact between three- and two-handles | "δ_kj", F:3899 |
| `upper_eq` | upper face = collar top minus open feet, plus free faces minus open three-feet | ∂⁺ after handle attachment; Spec 2 |

Derived names: `attachingSphere k`, `beltSphere j`, `keptPoint k`.

Nothing here is smooth. In particular no derivative condition is placed at the foot/free-face corners.

## 4. Provenance: `ExchangedChunk I i`

`I : WhitneyActionR3 (N.toLegacy X) H M`, where `T : RawMiddle B`, `N : PassNormalization T`,
`C : PostPassConfiguration N`, `X : PostPassTowers N C`, `J : RequestFamily N C X`, `H : ReturnedFamilyR3 J.toLegacy`
and `M : PrescribedMotionR3 H` are the request bridge's N-indexed data. The record is indexed by this one action.

| Field | Statement | Freedman |
|---|---|---|
| `triad`, `certificate`, `presentation` | §2 and §3 for this chunk | as above |
| `exchange` | `carrier = exchangedCarrier (B.raw.z i).carrier (I.removed i) (I.added i)`; this is R3's formula, with THIS action's moved traces of the canonical characteristic three-cells of B_i and B_(i+1) | F:3891–3893; p.450 F:3864–3866 |
| `side_eq`, `side_chart_eq` | side and side coordinates are those of the original chunk z_i | F:3275; action fixes level boundaries |
| `threeIndex`, `twoIndex`, `matching_eq` | three-handles are the original three-handles of X_i; two-handles are the augmented A collection; the matching is `N.matching i` | p.449–450 F:3821–3843; F:3896–3899 |
| `descending_eq` | attaching sphere k = `movedDescending I i k`, the set called `movedD` in `WhitneyActionR3.delta` | "(ιD's)", F:3897 |
| `ascending_eq` | belt spheres of honest X two-handles = the original X ascending spheres | "{A's}", F:3897 |
| `kept` | each crossing centre lies in `movedD ∩ movedA` of the matched pair | F:3899 |

`ascending_eq` is stated only for honest X indices. For K-component indices R3's carriers are images of immersed
complexes, not spheres, so equality with a belt sphere would be wrong; `kept` still ties those pairs to the action.

**Design assumption to review.** `side_eq` says the exchange does not touch the vertical side. This is what the
source text suggests (exchanged handles lie against the upper and lower frontiers), but Diagram 10.6 is missing from
the supplied text and this was not verified against it. If it is wrong, `ExchangedChunk` becomes harder to
inhabit; the frozen product target stays true.

## 5. The marked conclusion

`TriadProductR3 Z = TriadProduct Z`, unchanged from R1/R3: `e : Z.carrier ≃ₜ Z.lower × unitInterval`, identity on
the lower face at time 0, `x ∈ upper ↔ time = 1`, and equal to `side_chart` on the side (F:3275, F:3900–3901).

## 6. Frozen statements

- `cancellationProductTarget`: every certified triad with a cancelling presentation has a `TriadProduct`. OPEN.
- `oneChunkExchangeTarget I i := Nonempty (ExchangedChunk I i)`. An OPEN PORT. It is not claimed for arbitrary
  records: R3's `BlueprintR3` and `WhitneyActionR3` do not contain the geometry needed to derive it. Its truth
  depends on H1–H5 with certified meanings.
- `oneChunkProductTarget I i := ∀ Xc : ExchangedChunk I i, Nonempty (TriadProductR3 Xc.triad)`. OPEN, follows from
  `cancellationProductTarget`.
- `oneChunkTarget I i`: both halves.
- `finiteChunksTarget I`: for consecutive chunks `m … m+n−1` with `SharedSeams` (face incidence, equal side
  coordinates on shared side parts), simultaneous products that agree as ambient coordinates on shared sides. OPEN,
  follows from `oneChunkProductTarget` and the side clause of the product.
- `chunkTrajectoryBridgeTarget`: from a `ChunkSystem` and an `Itinerary` to `CompactBlockCharts (W U) (P × I)` whose
  blocks are the carriers, whose charts are the normalized marks, and which send the bottom point of `p` to `(p,0)`.
  **PROVED** in `ChunkTrajectoryBridge.lean` (`chunkTrajectoryBridgeTarget_holds`).
- `h6ToH7Target I`: the same for `CertifiedChunks I`, with conclusion `H7TargetR3 R`.

`CertifiedChunks.toCancelledChunksR3` projects to R3's `CancelledChunksR3 I` with the same triads and products.

## 7. The itinerary (H6→H7), and why interval normalization is data

A chunk product parametrizes each of its lines by `[0,1]`. A trajectory through two chunks therefore has length
two, and one through a single chunk has length one. The global chart needs one interval. `Itinerary S` carries,
per chunk, a bottom mark `base i : lower → P` and a time window `[start i, stop i]`; the mark of a point is
`(base, affine time in the window)`, a formula in the chunk's own product. Its laws:

| Law | Content | Freedman |
|---|---|---|
| `window` | `start < stop` | orientation of product lines |
| `rooted`, `start_zero` | a line starts at time 0 exactly on the physical bottom, at its own point | unique bottom marks; product on (W; V, V′), F:3902 |
| `two_legs` | `start = 0 ∨ stop = 1` | "never through more than two", F:3903 |
| `bottom_cover`, `forward`, `backward` | every bottom point starts a line; an unfinished line continues; a late line has a predecessor | complete product lines, F:3902–3904 |
| `continuation` | on `upper_i ∩ lower_j` the mark and time continue | shared faces, Spec 0 F:3608 |
| `faces` | chunks meet only in upper/lower faces or in sides | Spec 0, Spec 2 |
| `side_agree` | marks agree on shared sides | Spec 1–2 F:3610–3613 |
| `unique` | distinct points have distinct marks | uniqueness of product lines |

`unique` is the one global law. It was not reduced to local laws, because the reduction depends on how lines behave
on partially shared sides, which is exactly the information in the missing Diagram 10.6. The bridge proof derives
the rest: mark agreement on all overlaps, completeness (every `(p,s)` is attained), and properness on the target
side (over a compact set of bottom marks only finitely many chunks occur).

Not included: a law placing `stop = 1` endpoints on `range top`. The consumer is the unmarked product, so it is
not needed; a marked top would need it.

## 8. Binding to the relative cancellation chain

RC proves, for original Morse data, `C : SublevelSpace g (c₃ + b/4) ≃ₜ C₂.lowerSet`, with each end preserved as a
set, a deep fixed threshold and off-Z agreement. It lives in another overlay family and is not imported. The
presentation was shaped so a bridge can bind it: `baseMap` plays the lower sublevel with its collar, one matched
pair `(cell2 (matching k), cell3 k)` plays RC's pair, and `crossing` is RC's reference-face incidence. RC does not
give the top-level-to-top-level statement or the side marking; those are leaves C3 and C4 in PROOF_DAG.
