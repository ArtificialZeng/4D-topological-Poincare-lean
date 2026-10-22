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

## Exact remaining obligations (main target and the cap consumer)

Nothing below is proved or claimed.

### 1. Corrected inter-block seams (depth 0↔1 and 1↔2)

This is the central missing producer. The attaching map is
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

So `Y` must contain the depth-1↔2 seams, which requires item 1. Only then can `immersedCap_holds` be consumed for
the original `T`. Pair separation, sphere surgery, the algebraic dual, DET and Poincaré do not follow from an
atlas.

## Commits and receipts

| Commit | Content |
|---|---|
| `a61d7ab46` | Scope; targets frozen (`SmoothAtlasTarget`, sha256 in `TARGET_FREEZE.sha256`) |
| `34274cce4` | CP2 (`KinkCharts`); gate over 75 declarations |
| `9d64260c9` | CP3 (`BlockAtlas`); gate over 140 declarations |
| `0352b94c3` | CP4 (`MarkedAtlas`); gate over 208 declarations |
| this commit | This report |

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

Development used a scratch probe with the same Lean binary and `LEAN_PATH`, which produced no receipts.
