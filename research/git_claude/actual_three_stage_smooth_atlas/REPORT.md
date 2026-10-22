# CL-ACTUAL-THREE-STAGE-SMOOTH-ATLAS: native smooth structure on the original three-stage complement (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/actual_three_stage_smooth_atlas/`. Contract: integration `c7e5d2763`
(`coord/lead/tasks/CL-ACTUAL-THREE-STAGE-SMOOTH-ATLAS/TASK.md`). Consumer: the native immersed cap
(`77d5c990f`), Freedman 1982 Lemma 4.2, p. 388.

## Status

Three of the four frozen targets are proved (Final), each at its exact frozen type:

| Target | Proof | Content |
|---|---|---|
| `kinkPlumbingTarget` (CP2) | `kinkPlumbing_holds` | Explicit port disk charts of the actual block are open embeddings; exact transitions, including the actual plumbing map |
| `blockAtlasTarget` (CP3) | `blockAtlas_holds` | `C^∞` half-space atlas on the non-boundary points of every actual block |
| `depthOneMarkedAtlasTarget` (CP4) | `depthOneMarkedAtlas_holds` | `C^∞` structure on an open `W` of the ORIGINAL complement, with the marked chart equal to the SAME `innerOpenPoint` |
| `actualSmoothAtlasTarget` (main) | — | **OPEN.** Not claimed |

The gate `AuditSmoothAtlas-003` passes:
- 208 owned declarations over 4 modules, all std3, none unsafe, partial or implementedBy;
- the origin of every consumed declaration is checked;
- three exact raw consumers pass;
- it prints `MAIN_ACTUAL_SMOOTH_ATLAS_TARGET_OPEN_NOT_CLAIMED`.

The freeze files of this scope and of the four earlier scopes verify. Nothing has been independently
reviewed and nothing was pushed. The final original theorem remains INCOMPLETE.

**Seam continuation** (integration `27e6fcebd`, `CONTINUATION-CP4-SEAMS.md`). The seam targets were frozen
separately in `SeamTarget.lean`. The main target and every earlier byte are unchanged.

| Target | Proof | Content |
|---|---|---|
| `gammaJacobianTarget` | `gammaJacobian_holds` | The original outside base curve `gamma` has invertible Jacobian on `[0,1] × (−1/16, 1/16)`, and every actual attaching radius is `< 1/16` |
| `outsideArcFormulaTarget` | `outsideArcFormula_holds` | Over the outside arc `τ ∈ [1/2, 1]`, the ORIGINAL `explicitAttachMap` is the explicit outside point `parentCoord` |
| `outsideArcSeamChartTarget` | `outsideArcSeamChart_holds` | A crossing chart of the ORIGINAL quotient across the corrected depth-1↔2 seam over the open outside arc: open embedding, off the spine, both halves equal to the original outside charts, seam equal to the original `correctedMark`, `C^∞` transitions with `C^∞` inverses |
| `seamAtlasTarget` | — | **OPEN.** Not claimed |

The gate `AuditSeam-003` passes:
- 159 owned declarations over 6 modules, all std3;
- the origin of every consumed declaration is checked;
- the proofs are checked to consume `Edge.seam`, `outsideArcFormula_holds`, `isOpen_seam_blockUnion`, the IFT
  package, `child_mem` and `depth2_mem`;
- two exact raw consumers pass;
- it prints `SEAM_ATLAS_TARGET_AND_MAIN_ACTUAL_SMOOTH_ATLAS_TARGET_OPEN_NOT_CLAIMED`.

**Outside-seam atlas** (integration `643f0c43a`, `CL-ACTUAL-OUTSIDE-SEAM-ATLAS`). The targets were frozen in
`OutsideSeamTarget.lean` (third line of `TARGET_FREEZE.sha256`) before any proof.

| Target | Proof | Content |
|---|---|---|
| `outsideSeamAtlasTarget` (literal SPEC) | `outsideSeamAtlas_holds` | The footprint `outsideSeamSet T v` (depth-1 interior, depth-2 child interiors, outside-arc seam-chart ranges) is open and carries ONE `C^∞` atlas with every point interior, whose marked chart is literally `innerOpenPoint` |
| `outsideSeamCompatibleAtlasTarget` | `outsideSeamCompatibleAtlas_holds` | The SAME atlas also carries every concrete `seamChart T w` (source exactly `seamSrc (seamDelta T w) seamEps`), every parent CP3 chart off the spine, and every child CP3 chart, each with its exact original value |

The gate `AuditOutsideSeam-001` passes:
- 99 owned declarations over 3 modules, std3;
- origin, consumption and no-global-family checks;
- the exact raw consumer, which quantifies only `T`, `hT` and `v`.

**Local-arc parent half-collar** (integration `b44d67a3c`, `CL-ACTUAL-LOCAL-ARC-HALF-COLLAR`). The target and the
regularized formulas were frozen in `HalfCollarTarget.lean` (fourth line of `TARGET_FREEZE.sha256`) before any
proof.

| Target | Proof | Content |
|---|---|---|
| `localArcHalfCollarTarget` | `localArcHalfCollar_holds` | Over every open local-arc centre, an open half-collar `V × [0, ε)` into the ORIGINAL parent block. It is the ORIGINAL attaching map at depth 0, boundary exactly at depth 0, interior and equal to the CP3 `localChart` at positive depth, with an explicit continuous inverse and `C^∞` forward and inverse maps at positive depth |

The gate `AuditHalfCollar-001` passes:
- 130 owned declarations over 4 modules, std3;
- origin and consumption checks;
- the exact raw consumer.

**Local-arc crossing chart and integrated atlas** (integration `5cc8b8fad`, `CL-ACTUAL-LOCAL-ARC-CROSSING-CHART`). All
targets were frozen before proof: `LocalArcCrossingTarget.lean` (fifth freeze line) and
`LocalArcCrossingAtlasTarget.lean` (sixth).

| Target | Proof | Content |
|---|---|---|
| `localArcCrossingTarget` (CP1) | `localArcCrossing_holds` | The crossing chart over the open local arc. It is an open embedding into the ORIGINAL quotient with range in `T₃ − C₁₋₂`. The parent side is the proved half-collar and the child side the EXACT twisted `childCoord`. At depth zero it is the original corrected mark, equal to the parent's `explicitAttachMap`. Each open half has a `C^∞` coordinate map with open image and an explicit `C^∞` inverse |
| `localArcCollarInjTarget` (CP2 leaf) | `localArcCollarInj_holds` | Global injectivity of the regularized collar over the local arc. Same-child crossing charts preserve the exact `τ`, `ζ`, depth |
| `localArcAtlasTarget` (CP2) | `localArcAtlas_holds` | ONE `C^∞` atlas on an open `W ⊇ outsideSeamSet ∪` every local-arc corrected seam point. The SAME atlas carries the literal `innerOpenPoint` marked chart, every outside-arc seam chart, every CP3 chart, and a crossing chart at every local-arc centre with its exact formulas |

The gates pass:
- `AuditLocalArcCrossing-001`: 103 owned declarations;
- `AuditLocalArcCrossingAtlas-001`: 75 owned declarations.

Both are std3, with origin and consumption checks and an exact raw consumer.

**Seam junctions and the seam atlas** (integration `ad24908a4`, `CL-ACTUAL-SEAM-JUNCTION-ATLAS`). The junction target
was frozen in `JunctionTarget.lean` (seventh freeze line, commit `b3cc49d35`) before any proof. The terminal is the
UNCHANGED `seamAtlasTarget` of `SeamTarget.lean` (second freeze line); both hashes still verify.

| Target | Proof | Content |
|---|---|---|
| `seamJunctionTarget` (CP1) | `seamJunction_holds` | At BOTH concatenation junctions `τ = 1/2` and `τ = 0 ≡ 1` of every child: an open embedding into the ORIGINAL quotient on an explicit box (`‖ζ‖ < seamDelta`), range in `T₃ − C₁₋₂`. The parent half is the ORIGINAL port disk chart at `jParent`, the child half the ORIGINAL outside chart at the EXACT `childCoord`. The depth-zero value is the UNCHANGED `correctedMark` at `Re x`, and every corrected mark over `τ_j` is a value. The parent and child coordinate maps are `C^∞` with open images and `C^∞` inverses, and the transitions with EVERY `lasFamily` chart are smooth on the ACTUAL overlaps |
| `seamAtlasTarget` (CP2, terminal) | `seamAtlas_holds` | ONE open `W` of the ORIGINAL complement. It contains the parent interior off the spine, ALL child interiors, and EVERY corrected seam point with `‖n‖ < normalRadius` over the FULL circle. `W` carries ONE `C^∞` half-space atlas with every point interior and the SAME `innerOpenPoint` marked chart |

The gate `AuditSeamAtlas-002` passes:
- 473 owned declarations over the ten new modules, std3, none unsafe, partial or implementedBy;
- origin and consumption checks, and no global-transition family;
- two literal raw consumers.

`AuditSeamAtlas-001` is a kept failure: the gate caught a consumer elaboration error as `sorryAx`.

## The original model used (no replacement)

`ThreeStageLowSpineComplement T = threeStagePrefix T \ lowSpine T ⊆ BlockUnion T`. The quotient is taken by the
corrected edge seams. Each block `FiniteKinkPlumbing.Space sign` is an adjunction space of two kinds of piece.

**The outside.** `Outside n = outsideBase n × closedBall 0 normalRadius ⊂ ℂ × ℂ`, the disk minus `2n` open
port disks.

**One closed plumbing patch per kink.** It is realized as the closed cross `closedCrossSet normalRadius portRadius`
(`closedPlumbingHomeomorph`). Its port tori are glued to the outside as follows:
- left port `(k, false)`: `(t₁, t₂) ↦ (center + t₁, t₂)`;
- right port `(k, true)`: the patch point with realization `signedSwap (t₁, t₂)`. This is read from
  `GlobalSelfPlumbing.localPorts`.

## CP2: port disk charts and the plumbing transition (`KinkCharts.lean`)

**The chart (`diskChart sign a`).** It is defined on `diskSource a = {dist b (center a) < 1/2, ‖w‖ < normalRadius}`:
- when `portRadius ≤ dist b (center a)`, it is the outside point `(b, w)`;
- otherwise it is the patch point with realization `portMap a (b − center a, w)`. Here `portMap` is the identity
  at a left port and `signedSwap` at a right port.

**Seam coherence (`diskChart_le`).** At the port circle both formulas agree. This is the original
`FiniteKinkPlumbing.port_coherence`.

**Open embedding (`isOpenEmbedding_diskChart`).**
- Continuity holds on the two closed pieces separately.
- Injectivity: a patch point off both port faces is never an outside point (`cell_ne_lower`, from
  `adjunction_cell_eq_lower_iff`).
- Openness: the image has open preimages in the adjunction sum.
  - In patch `a.1` the preimage is `diskPoint ⁻¹' O`.
  - In every other patch it is empty. An outside point equal to a patch point of kink `k` lies on a port circle
    of kink `k` (`lower_eq_cell`), and centres are `2` apart.
  - In the outside it is `coords ⁻¹' O`.

**Transitions.**
- With the original `outsideChart` and `localChart`: the identity.
- Between the two charts of kink `k`: they meet exactly on `dist b (center (k, false)) < normalRadius`, and
  there the transition is the actual plumbing map (`plumbing_overlap`). This map exchanges base and normal
  coordinates, with conjugation for a negative kink:

  ```
  plumbSwap (b, w) = (center (k, true) + tw w, tw (b − center (k, false)))
  ```
- Between charts of different kinks: disjoint.
- `plumbSwap` and its inverse are affine, hence `C^∞`.

## CP3: the smooth atlas on every block interior (`BlockAtlas.lean`)

**Model chart.** The existing `InteriorHalfSpace.modelChart` is made explicit as `expMap`,
`x ↦ (exp x₀, x₁, x₂, x₃)`. Its inverse on `{y₀ > 0}` is `logMap`. Both are smooth.

**Generic `SmoothFamily`.** Take a covering family of genuine open charts from open subsets of `ℂ × ℂ`, with
globally smooth transition formulas. It yields:
- `ChartedSpace (EuclideanHalfSpace 4)` together with `IsManifold (𝓡∂ 4) ∞`. Every transition is
  `expMap ∘ ambientEquiv ∘ τ ∘ ambientEquiv⁻¹ ∘ logMap` (`transition_eq`).
- Every point is interior.
- Every chart is a `PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4)` (`chartDiffeo`). Both directions are proved through
  `contMDiffOn_iff`.

**The actual block (`blockFamily`).** The charts are the original `outsideChart` plus the CP2 disk charts, as maps
into the non-boundary points.
- Interiority uses the original `localInclusion_mem_iff` and `outsideInclusion_mem_iff`.
- Coverage is checked on every adjunction representative:
  - an outside point lies either in the free base or on a port circle;
  - a patch point uses the left chart when `‖r₂‖ < normalRadius` and the right chart when
    `‖r₁‖ < normalRadius`.

## CP4: the depth-1 marked structure in the original complement (`MarkedAtlas.lean`)

**The open set `W` (`depthOneSet T v`).** It consists of the non-boundary points of the ORIGINAL block `v`, inside
the ORIGINAL complement.
- `W` is open by the proved quotient openness `isOpen_blockIn_image`.
- Its charts are the CP3 charts off the spine, pushed through `blockIn`.
  - The spine is compact, hence closed (`isCompact_lowSpine`).
  - `blockIn` is an open embedding on non-boundary ranges, by `isEmbedding_blockIn` and `isOpen_blockIn_image`.

**The marked chart (`markedChart`).** It is defined on the annulus `|‖p_i‖ − 1| < collarWidth/2` and is the
composite of two maps.
1. `markFwd = (c + tw(rs (faceRadius − 1) p₂), tw(rs (innerRadius − 1) p₁))`, where `rs a` shifts the modulus
   by `a`. Its smooth inverse is `markInv`.
2. The right-port disk chart of kink `j`.

The result is a `PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (ℂ × ℂ) W ∞`. Its value at `p` is literally
`innerOpenPoint T v j (annulusMark p)` (`gMap_markFwd`):
- the angles are `p_i/‖p_i‖`;
- the radial parameters are `‖p_i‖ − 1`. This is the affine rescaling from `innerRadius` and `faceRadius`
  with slope `1`. The unit torus goes to `innerTorPoint`.

**Exact raw consumer (`exact_raw_marked_chart`).** It is stated in the input format of `immersedCapTarget`:
- `X := W`, which is `T2` and `C^∞`, with every point interior;
- `Y := ⊤`;
- `c := markedChart`, with raw annulus `1/64` and values in `W`.

Every hypothesis of the native immersed cap is therefore supplied EXCEPT the cut-loop nullity in `Y`.

## Seam continuation: the corrected depth-1↔2 seam over the outside arc

Fix a depth-2 vertex `w` with parent `v = (T.children 1 w).1`, generator `k`, and let `δ = seamDelta T w` be the
ORIGINAL attaching radius `ExplicitFiniteGeneratorTubes.radius`. The original seam is `Edge.seam`:
`explicitAttachMap (parent tube ∘ torusCoordinates) a ~ correctedMark a`.

**Where the original seam is smooth.** The tube is `closedPath = (local arc).trans (outside arc reversed)`.
- On the local arc `τ ∈ [0, 1/2]` it uses the PL clamp, the concave-corner `lateralHomeomorph` and the port
  junctions. It is NOT smooth there.
- On the outside arc `τ ∈ [1/2, 1]` it is the explicit outside family (`SeamFormula`, `outsideArcFormula_holds`):

  ```
  parentCoord (τ, ζ) = (4k + gamma(2 − 2τ, Re ζ), normalRadius · exp(i·normalAngle(2 − 2τ, Re ζ, Im ζ))),
  ζ = (δ/normalRadius)·n
  ```

  It is proved through `torusCoordinates`, `coordinateLift_spec`, `ExplicitProtectedTube.tube_apply`, the
  injectivity of `oldMap`, and `oldMap_outside`/`actualMap_outside`. At `τ = 1/2` the original `faces_one` applies.

**Jacobian (`SeamJacobian`).** The partials of `gamma` are computed explicitly. The determinant is `F₁F₂ + T₂`
(`jac_eq`; the identity was checked symbolically first) and is positive on `t ∈ [0,1]`, `|u| < 1/16` (`jac_pos`).
Every actual attaching radius is `< 1/16` (`seamRadius_lt`).

**Coordinates (`SeamCoords`).**
- `parentCoord` is `C^∞`. Its derivative is invertible wherever `0 < normalRadius + Im x`
  (`fderiv_parentCoord_isInvertible`, through four directional derivatives and a trivial kernel).
- `parentCoord` is injective on the parent half (`parentCoord_injOn`), read through the injectivity of the
  ORIGINAL attaching map.
- `ift_package`: a `C^∞` map with invertible derivative on `U` is open on `U`. If it is also injective there, it
  has a `C^∞` left inverse on `f '' U`.
- `childCoord (x, ζ) = ((R − Im x)·e(Re x), e(Re x)^m (normalRadius/δ) ζ)`, with `m` the original correction. It
  has the explicit `C^∞` inverse `childInv` through `Complex.arg` on the slit plane.

**Quotient openness (`SeamQuotient`).** `isOpen_seam_blockUnion`: let `A` be open in block `v` and `B` open in
block `w`, consistent across the seam (a boundary point of either is a seam point whose partner lies in the other).
Then `blockIn v '' A ∪ blockIn w '' B` is open in the ORIGINAL quotient.
- The proof reads the complement as a finite union of closed sets, through the original `region_layer_cover`,
  `disjoint_regions`, `node_overlap`, `adjacent_block_equal_iff` and `InfiniteCorrected.homeomorph`.
- Separation lemmas: `explicitAttachMap_ne_correctedMark` and `core_ne_tube`.

**The chart (`SeamChart`).** `Ψ = seamChart` is defined on `seamSrc δ (1/16) = {1/2 < Re x < 1, |Im x| < 1/16, ‖ζ‖ < δ}`:
- for `Im x ≥ 0`, the ORIGINAL outside point of block `w` at `childCoord`;
- for `Im x ≤ 0`, the ORIGINAL outside point of block `v` at `parentCoord`, with normal radius
  `normalRadius + Im x`.

The two definitions agree at `Im x = 0` by `Edge.seam` (`seam_agree`). It is an open embedding:
- continuity holds over the two closed halves;
- injectivity is block-wise, with seam separation across the blocks;
- openness goes through the adjunction quotient criterion. The port cells are empty. The lowers are coordinate
  preimages of `parentCoord '' W` (open by the IFT) and `childCoord '' W` (open via `childInv`). The halves are
  then glued by `isOpen_seam_blockUnion`.

It is off the spine:
- the child half by the original `depth2_mem`;
- the parent half has nonzero normal and lies off every port circle, so `outside_not_core` and then `child_mem`
  apply.

Coverage: every corrected-mark point with `‖n‖ < normalRadius` over the open arc `τ ∈ (1/2, 1)`.

**Exact raw consumer (`exact_raw_seam_chart`).** It is stated on the raw box `S` inside the ORIGINAL complement
subspace:
- an open embedding `Φ : S → T₃ − C₁₋₂`;
- coverage of the seam points;
- every point with `Im x = 0` is simultaneously `correctedMark a` in `w` and `explicitAttachMap a` in `v`, for the
  SAME `a`;
- the parent half is the original `outsideChart` at `parentCoord`, with a `C^∞` left inverse.

## Outside-seam atlas: one compatible atlas across the proved outside arcs

**Footprint (`outsideSeamSet`, literal from SPEC).** In the ORIGINAL complement, it is `depthOneSet T v` together
with, for every depth-2 child `w` of `v`:
- the non-boundary points of block `w`;
- the range of `seamChart T w`.

It is open (`isOpen_outsideSeamSet`):
- `depthOneSet` by CP4;
- the depth-2 interiors by the proved `isOpen_seam_blockUnion` with `A = ∅` (`isOpen_blockIn_two_image`; no new
  quotient-openness argument);
- the seam ranges by `isOpenEmbedding_seamChart`.

**Local-overlap producer (`LocalAtlas`).** `SmoothFamily` asks every transition to be smooth on all of `Ambient`.
The actual seam inverses are not: the parent `Q` comes from the IFT and is smooth only on the parent image, and
`childInv` uses the slit-plane argument. `LocalFamily` asks only

```
ContDiffOn ℝ ∞ τ {p | ∃ hp : p ∈ src i, map i ⟨p, hp⟩ ∈ range (map j)}   and   map i p = map j q → q = τ p.
```

The CP3 charts, the model conversion and the transition formula are repeated. The overlap membership of
`ambientEquiv.symm (logMap y)` is part of `lTransition_eq` and `lBackward_eq`, so the chain rule is applied
only on the overlap. `SmoothFamily.toLocal` shows the CP3 families are special cases.

**Charts (`osFamily`).**
- The CP4 parent charts: CP3 charts of block `v` off the closed spine, with empty sources filtered.
- Every CP3 chart of every child, through `blockIn T 2 w`. The quotient open embedding again comes from
  `A = ∅`; `depth2_mem` keeps the values in the complement.
- One concrete `seamChart T w` per child.

Each chart is an open embedding into the footprint subspace (`isOpenEmbedding_lift`).

**The nine overlap kinds (`os_trans_*`).**
- *Parent–parent*: the CP4 transitions.
- *Parent–child*: empty, by `child_not_mem_grandchild_region`.
- *Child–child*: the CP3 transitions within one child; across children empty, by `disjoint_regions`.
- *Parent–seam* (`par_seam`). If `Im x ≥ 0` the seam point is a depth-2 point, so a non-boundary parent point
  cannot equal it. Hence `Im x < 0`, and the block coordinates are exactly `parentCoord`; disk charts go
  through `diskChart_eq_outsideChart`. Transitions:
  - parent to seam: `Q`, smooth on the parent image, which contains the overlap;
  - seam to parent: `parentCoord`.
- *Child–seam* (`child_seam`). `Im x < 0` gives a non-boundary parent point. `Im x = 0` gives the corrected
  mark, which is a boundary point and hence in no block-interior chart. So `Im x > 0`, and the coordinates are
  `childCoord`. Transitions:
  - child to seam: `childInv`, smooth on the slit plane, which contains `childCoord '' seamSrc`;
  - seam to child: `childCoord`.

  Across children the overlap is empty.
- *Seam–seam*. For one chart the transition is the identity, by injectivity. Across siblings the overlap is
  empty, case by case:
  - two child halves lie in disjoint regions;
  - a child half and a parent half are separated as above;
  - two parent halves: equal outside points give equal bases `4k + gamma(…) = 4k' + gamma(…)`, with
    `|Re gamma| < 11/8` (`gamma_mem_corridor`). So `k = k'`, and the children coincide (`parent_base_inj`).

  This covers the full collars `|Im x| < 1/16`, not only the seam cores.

**Marked chart (`osMarkedChart`).** The CP4 `markFwd`/`markInv` is followed by the right-port disk chart of kink
`j`, now as a chart of this atlas. The source annulus is unchanged. The value is literally
`innerOpenPoint T v j (annulusMark p)` (`gMap_markFwd`).

**Exact raw consumer (`exact_raw_outside_seam_atlas`).** It quantifies only `T`, `hT` and `v`. The footprint is
written out from the ORIGINAL boundary sets and `seamChart`. One atlas carries:
- the literal marked chart, with the raw annulus `1/64`;
- every seam chart on its raw box.

## Local-arc parent half-collar

**The original local arc.** For `τ ∈ [0, 1/2]` the original tube is the local family at time `2τ`. In realization
coordinates it is

```
polarMap (localCoordinates negative (lineMap L R (2τ), Re ζ, Im ζ)).
```

This is proved for the WHOLE closed normal disk (`localArcFormula`). The proof goes through:
- `ExplicitProtectedTube.tube_apply`;
- the `Path.trans` formula (`periodicFamily_local`);
- the original `localFamily` and its sigma bound;
- injectivity of `oldMap` with `oldMap_local`, then `actualMap_local`, into the ORIGINAL block.

**The four non-smooth loci of the original formula.**
- The `graph` max-kinks at `π/2` and `3π/2`, inside `negativeBaseMap`.
- The PL `weight` kinks at `σ = ±gap/2`.
- The radii `normalRadius + max (±σ) 0`, with the concave corner at `σ = 0`.
- The `Path.trans` junctions. These are NOT treated here.

**Regularization at inward depth `d`** (`HalfCollarTarget`):
- `smoothMax d t = (t + √(t² + d²))/2`, and `smoothGraph` built from it;
- `smoothWeight d σ = 1/2 + (√((σ − gap/2)² + d²) − √((σ + gap/2)² + d²))/(2 gap)`;
- `collarRadius1/2 = normalRadius + (±σ + √(σ² + d²))/2 − d`.

At `d = 0` each is proved equal to the original (`HalfCollarAlgebra`). `collarReal` composes them with the
original affine longitudinal map.

**Explicit inverse (`collarInv`).**
- Radii: `σ = ρ₁ − ρ₂`, `d = (−2m + √(m² + 3σ²))/3` with `m = ρ₁ + ρ₂ − 2 normalRadius`. The radial map is a
  bijection of `ℝ²`. The recovered `d` is `≥ 0` exactly when `min ρ ≤ normalRadius`, that is on the closed cross.
- Phases: read through `argAt cᵢ` in the windows `(cᵢ − π, cᵢ + π)`, where `cᵢ` are the centre phases.
- Then the regularized angle inverse, the regularized base inverse, and the affine longitudinal inverse.

`collarInv` is a right inverse on ALL of `Ambient`, and a left inverse wherever both radii are positive and the
phases lie in their windows.

**The neighbourhood.** Around `((τ₀, ζ₀), 0)` the good region requires:
- `|σ| < gap`. At the centre this is strict, from the original graph cases (`centre_sigma`);
- `|d| < normalRadius/2`;
- both phases in their windows.

A product neighbourhood `V × (−ε, ε)` inside it supplies `V` and `ε`. There, at `d ≥ 0`:
- the radii lie in `(0, portRadius)`, and one is `≤ normalRadius − d/2`;
- the point lies in the closed cross and in the phase domain.

**Open embedding into the ORIGINAL parent block** (`isOpenEmbedding_halfCollar`). `V × [0, ε)` is homeomorphic to
`cross ∩ phaseDom ∩ collarInv⁻¹(V × (−ε, ε))`, which is open in the cross. The map continues through:
- `closedPlumbingHomeomorph.symm`;
- `Sigma.mk k`;
- the ORIGINAL `AdjunctionOffTrace.isOpenEmbedding_cellAwayMap`. No point is a port point, since both realization
  norms are `< portRadius`.

**Boundary and smoothness.**
- `C p` is a physical-boundary point iff `d = 0`: at `d = 0` both radii are `≥ normalRadius`.
- At `d > 0`, `C p` is a block-interior point in the open cross, equal to the CP3 `localChart`.
- On `d > 0` the forward map `collarReal` is `C^∞`. So is `collarInv` on the open positive-depth image, as the
  algebraic core composed with windowed polar coordinates. The radicand `m² + 3σ² = (2√(σ² + d²) − d)²` is
  positive there.

**What this does NOT give.**
- Charts over the junctions `τ = 1/2` and `τ = 0 ≡ 1`.
- The crossing chart gluing this half-collar to the child half across the local-arc seam (`isOpen_seam_blockUnion`
  with matched boundary images).
- Its compatibility with `osFamily`, and `seamAtlasTarget`.

## Local-arc crossing chart and integrated atlas

**CP1: the crossing chart (`LocalArcCrossing`).** The proved half-collar is unpacked as `HalfCollarData`, and its
SAME `V`, `ε`, `c₁`, `c₂`, `C` are used throughout. The crossing width is `min ε (1/16)`. On
`q = (x, ζ)`, `τ = Re x`:
- `Im x ≥ 0`: the ORIGINAL child outside point at the EXACT twisted `childCoord`.
- `Im x < 0`: `blockIn` of the half-collar at depth `−Im x`.
- `Im x = 0`:
  - the child point is the ORIGINAL `correctedMark (circleCoordinate.symm τ, (normalRadius/δ)ζ)` (`cm_seamA`);
  - the half-collar's depth-zero clause makes the parent point the ORIGINAL `explicitAttachMap` of the same
    parameter (`eam_seamA`);
  - the ORIGINAL `Edge.seam` identifies the two (`cross_seam_agree`).

The outside-arc `childInv` branch is off by one on the local arc. The new branch is `childInvL`, with
`τ = arg/(2π)`: `C^∞` on the slit plane, a left inverse for `τ ∈ (0, 1/2)`, a right inverse everywhere.

Open embedding:
- injectivity:
  - child side: through `childInvL`;
  - parent side: through the half-collar's injectivity;
  - across: positive-depth parent points are block-interior, never depth-2 points.
- openness: the parent part is open by the half-collar's open embedding; the child part via `childInvL`. They are
  glued by `isOpen_seam_blockUnion`, with matched boundary images from the half-collar boundary clause and the
  seam identities.

Off the spine:
- child side: `depth2_mem`;
- parent side: both realization components are nonzero (radii `≥ normalRadius − d > 0`), so `local_not_core` and
  `child_mem` apply.

Half-side smoothness:
- `crossParent` and `crossParentInv`: the negative image is the half-collar's open positive-depth image cut out by
  its continuous explicit inverse;
- `childCoord` and `childInvL`.

`collarReal` is not claimed smooth across zero depth.

**CP2 leaf: global injectivity (`LocalArcCrossingInj`).** Suppose `collarReal p = collarReal p'` over the local arc.
1. The radii give `σ` and `d`.
2. The phases agree modulo `2π`.
3. The angle inverse reads back `Im ζ` and forces `l + εk = 0`.
4. `θ − σ = s + Re ζ/2 + const` in both kink cases. The longitudinal interval has length `≤ π + 1/4`, which forces
   `k = 0`.
5. The inverses then recover `p`.

**CP2: one integrated atlas (`LocalArcCrossingAtlas`).** `lasFamily` is `osFamily` plus one crossing chart per child
and local-arc centre, with data chosen from the proved half-collar. Every ordered transition is proved on the
ACTUAL overlap:
- Old–old: the `osFamily` transitions.
- Parent CP3 and crossing (`par_cross`): they meet only on the negative half, through a disk chart of the same kink.
  There the CP3 patch coordinates are `crossParent`, via `diskChart_in` and injectivity of `localsInclusion`. The
  transitions are `crossParentInv ∘ patchCoord` and `patchCoordInv ∘ crossParent`.
- Child CP3 and crossing (`childcp3_cross`): only on the positive half of the same child, at `childCoord`. The seam
  point is a boundary corrected mark, so it lies in no interior chart. Siblings are disjoint.
- Outside-arc seam chart and crossing (`seam_cross_empty`): disjoint.
- Crossing and crossing:
  - same child: the IDENTITY (`cross_cross_same`);
  - siblings: disjoint (`cross_cross_ne`).

The marked chart is the CP4 marking in the same parent disk chart, literally `innerOpenPoint`.

## Seam junctions and the seam atlas

**The defect, diagnosed, not assumed away.** At `τ = 1/2` and `τ = 0 ≡ 1` the original attaching map is the
`Path.trans` of the local and outside arcs. In port polar coordinates around the port centre `(k, j)`, the two collars
have different slice derivatives (`JunctionDeriv`):
- local: `m_A Δ = (⟨−s·2(R−L)Δ₁ + Δ₂, Δ₂⟩, ⟨sΔ₃/2, Δ₄⟩)`;
- outside: `m_B Δ = (⟨−s(3/2)Δ₁, Δ₂⟩, ⟨sΔ₃/2, Δ₄⟩)`.

So the original concatenation is only `C⁰` across the junction, and no chart can make both old collars smooth there at
once. The frozen target never asks for that: it asks for a NEW chart compatible with the old ones on ACTUAL overlaps.
The integration guidance `9629f073d` agrees. Its warning about the radial slope `−(2π + 1/2)` of the negative sign at
`0 ≡ 1` is covered, because the construction below never compares slopes. It interpolates only inside a cone and is
EXACTLY an old collar outside it.

**The junction chart** (`JunctionFormula` … `JunctionChart`). On `q = (x, ζ)` near `x = τ_j`, with
`X = s_j (Re x − τ_j)` and depth `H = −Im x`:
- `Im x ≥ 0`: the ORIGINAL child outside point at the EXACT `childCoord`. At `0 ≡ 1` the lift is `x + 1`, where `eArg`
  is periodic.
- `Im x < 0`: the ORIGINAL port disk point (`cdisk`) of the cone-smoothed polar point
  `jPolar = jLocal + jWeight • (jOut − jLocal)`, where `jWeight = 1 − smoothTransition(2X/H)`. It is EXACTLY the old
  outside collar `parentCoord` for `X ≤ 0` and EXACTLY the old local collar for `X ≥ H/2`; it blends only in the cone
  `0 < X < H/2`.
- `Im x = 0`: the UNCHANGED `correctedMark`. The ORIGINAL `Edge.seam` identifies it with the parent's
  `explicitAttachMap` (`jSeam_agree`, `eam_jPoint`).

The parent half is strongly monotone in a pairing (`JunctionBlend`). This gives injectivity and an invertible
derivative, and the IFT gives `C^∞` inverses on open images (`jParent_inverse`, `jChild_inverse`).

**Open embedding** (`JunctionOpen`, `JunctionDisk`, `JunctionChartOpen`):
- injectivity and range in `T₃ − C₁₋₂` (`injective_jChart`, `jChart_mem`);
- openness point by point:
  - interiors: the original quotient criteria;
  - off the slice: the chart IS the old seam chart (`jChart_eq_seamChart`, `X < 0`, lifted parameter) or the old
    crossing chart (`jChart_eq_crossChart`, exact-collar cone);
  - on the junction slice: half-ball surjectivity of the closed polar map (`halfball`), glued by the ORIGINAL
    `isOpen_seam_blockUnion`.

**Transitions on actual overlaps** (`JunctionCompat`). `compatOn_of_local`: a transition is smooth on the actual
overlap as soon as, near each overlap point, every partner is given by one function smooth there.
- Parent CP3 charts: the ORIGINAL `blockFamily` transition composed with `jParent` or its IFT inverse.
- Child CP3 charts: `childCoord` and the windowed inverse `childInvJ`.
- Outside seam chart of the same child:
  - on the parent half, the IFT inverses of `parentCoord` and `jParent`;
  - off it, the partner is EXACTLY `q + jLift j` (`seam_j_child`, by the circle-window inverse);
  - at seam points the overlap lies at `X < 0`, where the junction chart IS the old seam chart on a neighbourhood.
- Crossing charts of the same child:
  - on the parent half, `crossParentInv ∘ patchCoord ∘ jParent` and `Q ∘ patchCoordInv ∘ crossParent`;
  - off it, the partner is the SAME point;
  - at seam points the overlap lies in the exact-collar cone.
- Siblings: no overlap (`jChart_ne_child`, `seam_j_ne` via the base separation `jBase_sep`, `cross_j_ne` via
  `sigma_eq_of_local`/`outside_ne_local`).

**One atlas** (`SeamAtlas`). `saSet = lasSet ∪` the ranges of both junction charts of every child, and
`saFamily : LocalFamily` over `LIndex T v ⊕ (ChildOf T v × Bool)`:
- old–old: `lasFamily.trans`, unchanged;
- old–junction: `compat_las`;
- junction–junction (`compat_jj`): the identity on one chart. Distinct junction charts meet only on the parent half
  (`jj_child` with the `π/2` window, `jSW_disj`), where the transition is the ORIGINAL `blockFamily` transition between
  the two port disk charts.

Full circle coverage (`seam_mem_saSet`), by the circle parameter `τ ∈ [0, 1)` (`AddCircle.equivIco`):
- `(0, 1/2)`: crossing charts;
- `(1/2, 1)`: the outside seam chart;
- `0 ≡ 1` and `1/2`: the junction charts.

The marked chart is built exactly as before.

## Exact remaining obligations (main target and the cap consumer)

Nothing below is proved or claimed.

### 1. Corrected inter-block seams (depth 0↔1 and 1↔2)

**Status after the seam continuation.** For every depth-1↔2 seam, the crossing chart over the open outside arc
`τ ∈ (1/2, 1)` is proved (`outsideArcSeamChart_holds`). The remaining seam DAG, in dependency order:

- **1a. Local-arc smoothing, depth 1↔2 (PARTLY PROVED).**
  - Done: the parent inward half-collar over every open local-arc point (`localArcHalfCollar_holds`). Its
    regularization treats the graph kinks, the weight kinks and the concave radial corner.
  - Done: the crossing chart over the open local arc (`localArcCrossing_holds`). Its compatibility with every
    `osMap` chart and with itself, and one integrated atlas, are also done (`localArcAtlas_holds`).
  - Done (`CL-ACTUAL-SEAM-JUNCTION-ATLAS`): the junction charts at `τ = 1/2` and `τ = 0 ≡ 1`
    (`seamJunction_holds`), with the kink resolved by the exact-collar cone smoothing and the circle seam by the lift
    `x + 1`. See the junction section.
- **1b. Compatibility of the seam chart with the CP3 charts (PROVED, outside-seam atlas).** All nine overlap
  kinds are proved, including the CP2 port-disk charts and sibling seams. See the outside-seam section.
- **1c. `seamAtlasTarget` (PROVED, `seamAtlas_holds`).** One atlas with the SAME marked chart on an open `W`
  containing the parent interior, all depth-2 child interiors and every depth-1↔2 corrected seam point of `v` over the
  full circle.
- **1d. The depth-0↔1 seam (OPEN).** It has the same tube structure, but its tube core circle lies on the spine
  (`attachCylinder` at time 0 is `tubeCore`, which is `explicitAttachMap` at normal zero). The analogues of
  `seamChart_mem` and `isOpen_seam_blockUnion` for `(0, v)` are not yet stated. The coordinate leaves (`SeamCoords`)
  are depth-independent.

Historical description (kept from the CP4 report). The attaching map is
`explicitAttachMap = ExplicitFiniteGeneratorTubes.tube ∘ torusCoordinates`. From the definitions (observed,
not formalized), its tube is built from three non-smooth pieces:
- **Path concatenation.** `ParametricCirclePasting.closedPath`, which is `Path.trans` of a local arc and an
  outside arc. This doubles the speed at the junctions.
- **A PL clamp.** `BoundaryPeriodicLocal.weight σ = min 1 (max 0 ((gap/2 − σ)/gap))`, which enters `angleMap`. It
  has kinks at `σ = ±gap/2`.
- **A lateral homeomorphism.** `LocalPlumbingBoundary.lateralHomeomorph` passes through the concave corner torus
  `‖z₁‖ = ‖z₂‖ = normalRadius` of the cross.

So the CP3 block atlases cannot just be glued along the original attaching map in block coordinates. This is
not a defect of the model:
- the topological space is unchanged;
- the original map is a topological embedding;
- only the naive route fails.

What is needed is an explicit smoothing in a collar of each attaching solid torus:
- tube coordinates `(θ, u, v, s)`;
- reparametrization of the parent's coordinates near the PL loci and the concave corner;
- proofs that these new charts agree smoothly with the CP3 charts away from those loci.

### 2. Physical boundary and corners

Half-space boundary charts are needed in five places:
- the faces `‖w‖ = normalRadius` (`∂₊`);
- the root's convex corner torus `‖z‖ = outerRadius, ‖w‖ = normalRadius`;
- the concave corner tori `‖z₁‖ = ‖z₂‖ = normalRadius` in every patch;
- the free attaching regions of the depth-2 blocks (for the absent depth-3 caps);
- the concave corners along the boundary of each attaching solid torus.

Corner straightening (`z ↦ z²` for convex corners, `z ↦ z^{2/3}` for concave ones) is compatible with the
interior charts away from the corner sets. None of these charts is constructed yet.

### 3. Depth-0 and depth-2 block interiors in the quotient

Depth 2 is now done: `isOpen_blockIn_two_image` (the seam lemma with `A = ∅`). The rest of this item is the
earlier description. The quotient openness `isOpen_blockIn_image` exists only for depth 1. Depth 0 and depth 2 need the analogue
before CP3 can place those blocks in the complement. The root block also carries the depth-0 core and the
attachment cylinders, which must be removed (the spine is closed, by CP4).

### 4. Working-interior nullity

In realization coordinates, the cut loop of `innerOpenPoint` is `θ ↦ (innerRadius·e^{iθ}, faceRadius·β)`. This is
a meridian of the second-sheet core of block `v`.
- It is expected NOT to be null in `W`, since it links that core. This is a heuristic and is not formalized.
- Its null homotopy (`innerPi1Zero_holds`) passes into the depth-2 blocks.

So `Y` must contain the depth-1↔2 seams over full longitudes, both arcs included. 1a and 1c are now proved, so
`saSet T v` contains every such seam point. What remains before `immersedCap_holds` (frozen
`immersedCapTarget`, `native_torus_generator_immersed_cap`) can be consumed with `X := saSet T v`, `Y := ⊤`,
`c := saMarkedChart`, nothing of which is claimed:
- **4a. Nullity in `W`.** A null homotopy of `cutLoop ⊤ c … β` with image inside `saSet T v`. The proved nullity
  (`innerPi1Zero_holds`) is not known to stay inside `W`. It may cross:
  - the physical boundary faces `‖w‖ = normalRadius` and corners of the depth-1/2 blocks (item 2);
  - the free attaching regions of the depth-2 blocks;
  - the depth-0 block (item 3, seam 1d).

  Either push it into `W`, or enlarge `W` by those charts first.
- **4b. Model identification at consumption.** The consumer's `JFour`/`ICoord` and `NativeImmersedCap.annulus` must
  be matched with `𝓡∂ 4`, `𝓘(ℝ, Ambient)` and `ThreeStageSmoothAtlas.annulus`; the two annulus definitions are
  textually identical. `T2Space (saSet T v)` is found by instance inference (scratch check, not in a receipt).
- **4c.** Pair separation, sphere surgery, the algebraic dual, DET and Poincaré do not follow from an atlas.

No depth-0 seam chart, physical corner chart, global atlas or infinite Casson/DET statement is claimed.

## Commits and receipts

| Commit | Content |
|---|---|
| `a61d7ab46` | Scope; targets frozen (`SmoothAtlasTarget`, sha256 in `TARGET_FREEZE.sha256`) |
| `34274cce4` | CP2 (`KinkCharts`); gate over 75 declarations |
| `9d64260c9` | CP3 (`BlockAtlas`); gate over 140 declarations |
| `0352b94c3` | CP4 (`MarkedAtlas`); gate over 208 declarations |
| `ff5806706` | CP2–CP4 report |
| `bebf0a080` | Seam targets frozen (`SeamTarget`, second line of `TARGET_FREEZE.sha256`) |
| `5f17a51a7` | Seam leaves: `gammaJacobian_holds`, `outsideArcFormula_holds`; gate over 53 declarations |
| `beaac312e` | Seam chart (`SeamCoords`, `SeamQuotient`, `SeamChart`): `outsideArcSeamChart_holds`; gate over 159 declarations |
| `9d66c12bd` | Report with the seam section and the remaining seam DAG |
| `8b521ce9e` | Outside-seam targets frozen (`OutsideSeamTarget`, third line of `TARGET_FREEZE.sha256`) |
| `f5b2c1cb2` | Outside-seam atlas (`LocalAtlas`, `OutsideSeamAtlas`); gate over 99 declarations |
| `7d6e0752d` | Report with the outside-seam section |
| `e72dab0fd` | Half-collar target and regularized formulas frozen (`HalfCollarTarget`, fourth line of `TARGET_FREEZE.sha256`) |
| `d88333e54` | Half-collar proof (`HalfCollarAlgebra`, `HalfCollarFormula`, `HalfCollar`); gate over 130 declarations |
| `3b2b6d13f` | Report with the half-collar section |
| `034fbbbfd` | Crossing target frozen (`LocalArcCrossingTarget`, fifth freeze line) |
| `c1d1b2606` | Crossing chart CP1 (`LocalArcCrossingCoords`, `LocalArcCrossing`); gate over 103 declarations |
| `1f9b310b4` | CP2 targets frozen (`LocalArcCrossingAtlasTarget`, sixth freeze line) |
| `8079fcfe3` | CP2: injectivity and integrated atlas (`LocalArcCrossingInj`, `LocalArcCrossingAtlas`); gate over 75 declarations |
| `c78eda91c` | Report with the crossing section |
| `b3cc49d35` | Junction target frozen (`JunctionTarget`, seventh freeze line) |
| `50dac0e91` | Junction formulas and slice derivatives (`JunctionFormula`, `JunctionDeriv`) |
| `cadc4dc84` | Cone smoothing: strong monotonicity and invertible derivative (`JunctionBlend`) |
| `9f0412874` | Closed parent half and half-ball surjectivity (`JunctionOpen`) |
| `ed3069f5f` | Closed port disk point and port polar inverse (`JunctionDisk`) |
| `2fc749c19` | The junction chart in the original quotient (`JunctionChart`) |
| `63a3f1bbd` | The junction chart is an open embedding (`JunctionChartOpen`) |
| `e780433da` | CP1: transitions with every `lasFamily` chart, `seamJunction_holds` (`JunctionCompat`) |
| `7106263cd` | CP2: one seam atlas, full circle coverage, `seamAtlas_holds` (`SeamAtlas`) |
| `1e295f3f9` | Gate `AuditSeamAtlas` over 473 declarations; two raw consumers |
| this commit | This report, with the junction section |

| Receipt | Exit | Notes |
|---|---|---|
| `SmoothAtlasTarget-001` | 0 | Targets frozen. |
| `KinkCharts-001` | 0 | |
| `AuditSmoothAtlas-001` | 0 | 75 declarations; CP2 and its raw consumer. |
| `BlockAtlas-001` | 0 | |
| `AuditSmoothAtlas-002` | 0 | 140 declarations; CP2, CP3 and two raw consumers. |
| `MarkedAtlas-001` | 0 | Deprecation and style warnings only; kept. |
| `MarkedAtlas-002` | 0 | Clean rebuild. |
| `AuditSmoothAtlas-003` | 0 | 208 declarations over 4 modules, std3. Prints `CP2_KINK_PLUMBING_CP3_BLOCK_ATLAS_CP4_DEPTH_ONE_MARKED_ATLAS_PROVED_EXACT_FROZEN_TYPES`, `MAIN_ACTUAL_SMOOTH_ATLAS_TARGET_OPEN_NOT_CLAIMED` and `KINK_PLUMBING_BLOCK_ATLAS_MARKED_CHART_EXACT_RAW_CONSUMERS_PASS`. |

| `SeamTarget-001` | 0 | Seam targets frozen. |
| `SeamJacobian-001` | 0 | Linter warnings only. |
| `SeamFormula-001` | 0 | |
| `AuditSeam-001` | 0 | 53 declarations over 3 modules, std3. |
| `SeamCoords-001` | 0 | Unused-simp-argument linter warnings only. |
| `SeamQuotient-001` | 0 | |
| `SeamChart-001` | 0 | |
| `AuditSeam-002` | 1 | Failure, kept: the new raw consumer's binders were inferred as `ℂ × ℂ`. The owned-declaration checks had already passed. |
| `AuditSeam-003` | 0 | 159 declarations over 6 modules, std3. Prints `OUTSIDE_ARC_SEAM_CHART_PROVED_EXACT_FROZEN_TYPE`, `SEAM_ATLAS_TARGET_AND_MAIN_ACTUAL_SMOOTH_ATLAS_TARGET_OPEN_NOT_CLAIMED`, `SEAM_OUTSIDE_FORMULA_EXACT_RAW_CONSUMER_PASS` and `SEAM_CHART_EXACT_RAW_CONSUMER_PASS`. |

| `OutsideSeamTarget-001` | 0 | Outside-seam targets frozen. |
| `LocalAtlas-001` | 0 | Unused-simp-argument warnings only; kept. |
| `LocalAtlas-002` | 0 | Clean rebuild. |
| `OutsideSeamAtlas-001` | 0 | |
| `AuditOutsideSeam-001` | 0 | 99 declarations over 3 modules, std3. Prints `OUTSIDE_SEAM_ATLAS_AND_COMPATIBLE_ATLAS_PROVED_EXACT_FROZEN_TYPES`, `LOCAL_ARC_JUNCTIONS_SEAM_ATLAS_DEPTH0_CORNERS_NULLITY_MAIN_TARGET_OPEN_NOT_CLAIMED`, `OUTSIDE_SEAM_ALL_OWNED_STD3_SAFETY_PASS` and `OUTSIDE_SEAM_ATLAS_EXACT_RAW_CONSUMER_PASS`. |

| `HalfCollarTarget-001` | 0 | Half-collar target frozen. |
| `HalfCollarAlgebra-001` | 0 | |
| `HalfCollarFormula-001` | 0 | |
| `HalfCollar-001` | 0 | |
| `AuditHalfCollar-001` | 0 | 130 declarations over 4 modules, std3. Prints `LOCAL_ARC_HALF_COLLAR_PROVED_EXACT_FROZEN_TYPE`, `JUNCTIONS_CROSSING_CHART_SEAM_ATLAS_NULLITY_MAIN_TARGET_OPEN_NOT_CLAIMED`, `HALF_COLLAR_ALL_OWNED_STD3_SAFETY_PASS` and `HALF_COLLAR_EXACT_RAW_CONSUMER_PASS`. |

| `LocalArcCrossingTarget-001` | 0 | Crossing target frozen. |
| `LocalArcCrossingCoords-001` | 0 | |
| `LocalArcCrossing-001` | 0 | |
| `AuditLocalArcCrossing-001` | 0 | 103 declarations over 3 modules, std3. Prints `LOCAL_ARC_CROSSING_CHART_PROVED_EXACT_FROZEN_TYPE` and `LOCAL_ARC_CROSSING_EXACT_RAW_CONSUMER_PASS`. |
| `LocalArcCrossingAtlasTarget-001` | 0 | CP2 targets frozen. |
| `LocalArcCrossingInj-001` | 0 | |
| `LocalArcCrossingAtlas-001` | 0 | |
| `AuditLocalArcCrossingAtlas-001` | 0 | 75 declarations over 3 modules, std3. Prints `LOCAL_ARC_COLLAR_INJECTIVITY_AND_INTEGRATED_ATLAS_PROVED_EXACT_FROZEN_TYPES`, `JUNCTIONS_SEAM_ATLAS_NULLITY_MAIN_TARGET_OPEN_NOT_CLAIMED` and `LOCAL_ARC_ATLAS_EXACT_RAW_CONSUMER_PASS`. |

| `JunctionTarget-001` | 0 | Junction target frozen. |
| `JunctionFormula-001`, `JunctionDeriv-001`, `JunctionBlend-001`, `JunctionOpen-001`, `JunctionDisk-001`, `JunctionChart-001`, `JunctionChartOpen-001` | 0 | |
| `JunctionCompat-001` | 0 | |
| `SeamAtlas-001` | 0 | |
| `AuditSeamAtlas-001` | 1 | Failure, kept: the junction raw consumer had an implicit binder type and a missing `open Topology`. The gate caught the resulting `sorryAx`; the owned-declaration checks had already passed. |
| `AuditSeamAtlas-002` | 0 | 473 declarations over 10 modules, std3. Prints `SEAM_JUNCTION_AND_SEAM_ATLAS_PROVED_EXACT_FROZEN_TYPES`, `WORKING_INTERIOR_NULLITY_IMMERSED_CAP_DEPTH0_CORNERS_GLOBAL_ATLAS_DET_MAIN_TARGET_OPEN_NOT_CLAIMED`, `SEAM_ATLAS_ALL_OWNED_STD3_SAFETY_PASS` and `SEAM_ATLAS_EXACT_RAW_CONSUMER_PASS`. |

Development used a scratch probe with the same Lean binary and `LEAN_PATH`, which produced no receipts.
