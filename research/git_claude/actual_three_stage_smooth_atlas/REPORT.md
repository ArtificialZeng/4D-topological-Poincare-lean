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

## Exact remaining obligations (main target and the cap consumer)

Nothing below is proved or claimed.

### 1. Corrected inter-block seams (depth 0↔1 and 1↔2)

**Status after the seam continuation.** For every depth-1↔2 seam, the crossing chart over the open outside arc
`τ ∈ (1/2, 1)` is proved (`outsideArcSeamChart_holds`). The remaining seam DAG, in dependency order:

- **1a. Local-arc smoothing, depth 1↔2 (OPEN).** The seam points over `τ ∈ [0, 1/2]` and the two path
  junctions `τ = 1/2` and `τ = 1 ≡ 0` are not covered by any chart. There the original tube passes through the PL
  clamp (kinks at `σ = ±gap/2`), the concave-corner `lateralHomeomorph` and the `Path.trans` junctions. An
  explicit collar smoothing is required. The topological space stays fixed; only new charts are allowed.
- **1b. Compatibility of the seam chart with the CP3 charts (partly available).** On the parent half, the seam
  chart differs from the original `outsideChart` of `v` by `parentCoord`, which has a proved `C^∞` inverse; on the
  child half it differs from `outsideChart` of `w` by `childCoord` and `childInv`. These are exactly the frozen
  transition clauses. The overlaps with the CP2 port-disk charts are not separately proved.
- **1c. `seamAtlasTarget` (OPEN).** This assembles the CP4 `W`, the depth-2 child interiors and ALL interior seam
  points of `v` into one `C^∞` atlas with the SAME marked chart. It needs 1a, 1b, and item 3 for depth 2 (quotient
  openness of the depth-2 block interiors).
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

The quotient openness `isOpen_blockIn_image` exists only for depth 1. Depth 0 and depth 2 need the analogue
before CP3 can place those blocks in the complement. The root block also carries the depth-0 core and the
attachment cylinders, which must be removed (the spine is closed, by CP4).

### 4. Working-interior nullity

In realization coordinates, the cut loop of `innerOpenPoint` is `θ ↦ (innerRadius·e^{iθ}, faceRadius·β)`. This is
a meridian of the second-sheet core of block `v`.
- It is expected NOT to be null in `W`, since it links that core. This is a heuristic and is not formalized.
- Its null homotopy (`innerPi1Zero_holds`) passes into the depth-2 blocks.

So `Y` must contain the depth-1↔2 seams over full longitudes, both arcs included. This requires 1a and 1c; the
outside-arc chart alone does not carry a full longitude. Only then can `immersedCap_holds` be consumed for
the original `T`. Pair separation, sphere surgery, the algebraic dual, DET and Poincaré do not follow from an
atlas.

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
| this commit | This report, with the seam section and the remaining seam DAG |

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

Development used a scratch probe with the same Lean binary and `LEAN_PATH`, which produced no receipts.
