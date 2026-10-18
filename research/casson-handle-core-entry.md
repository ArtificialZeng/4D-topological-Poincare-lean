# Genuine Casson-handle core: source and API entry audit

Date: 2026-10-16. This document began as source/API research, not a new Lean theorem or a
conditional Casson-handle interface. The verified low-homotopy module was
left frozen. No Casson-handle conclusion has been added as a definition field.

## Implementation update after the entry audit

The unified project now checks 114 local modules on Lean 4.35.0-rc3, including
the following actual constructions. The 4435-job build and 2054 selected declaration
axiom queries pass; `build435/main-verification.json` records their source
hashes and explicitly does not certify the original theorem or a submission.

* `ExplicitKinkCore`, `ExplicitKinkDifferential`, and
  `KinkNormalCrossingChart` construct the polynomial sphere immersion with
  its one transverse double point and an actual ambient smooth chart.
  The whole core image in that chart is exactly its two coordinate axes.
  The selected closed disk has only a continuous embedding parametrization;
  smoothness of that selected parametrization is not claimed.
* `ActualKinkLoop`, `KinkCoreCircle`, `NextCoreRetraction`, and
  `FiniteKinkCoreTower` construct actual singular disk images and their
  finite iterative adjunctions. The old stage map is null-homotopic and
  kills every fundamental-group class. Every finite stage retracts onto
  its actual terminal child core and remains homotopy equivalent to a
  circle; no simple-connectivity assertion for a finite stage is made.
* `KinkyPlumbing`, `GlobalSelfPlumbing`, and `GlobalPlumbingCollar`
  construct actual signed local and compact global quotients with derived
  compact Hausdorff topology, actual boundary solid-torus markings, and
  an outer product collar containing an ambient open neighborhood of the
  marking. They do not yet identify the global quotient with a regular
  neighborhood of the separately constructed singular core. A rounded
  compact manifold-with-boundary recognition, zero framing, and the
  absolute one-handlebody normal form remain missing.
* `GlobalPlumbingCore`, `LocalPlumbingRetraction`, and
  `GlobalPlumbingRetraction` now construct the actual global disk by
  closed-piece pasting, prove its unique double fiber and exact marking,
  and strongly deform the actual compact global quotient onto that actual
  core image. The entire core is fixed throughout. Both signed port
  formulas agree with the outside normal contraction at every time, and
  the actual product quotient proves joint continuity of the descended
  global homotopy. This is an actual core comparison, not yet a
  regular-neighborhood recognition or invertible ambient compression.
* `PinchedConvexCore`, `GlobalPlumbingCoreCircle`, and
  `GlobalPlumbingCircle` construct the actual marked-circle retraction and
  prove that the whole compact global quotient has that circle's homotopy
  type. Its inverse is the actual embedded marked circle. Filling that
  actual circle makes a map of the entire actual space null-homotopic.
  `GlobalPlumbingFilling` constructs the actual radius-three disk in
  closed-cell coordinates, its exact outer-marked boundary, and actual
  child fillings in adjunctions along that outer mark.
* `PlumbingCrossingChart` embeds the entire actual compact local plumbing
  in the actual polynomial crossing chart. Complete image, inverse
  coordinate, branch, and outer-port formulas are proved. The real
  parameter and the Boolean conjugation sign remain independent; no
  orientation or framing identification is claimed.
* `GlobalPlumbingInterior`, `GlobalPlumbingSeam`, and
  `GlobalPlumbingSeamOpen` define an actual open interior by exactly
  port-compatible inequalities and construct actual open embeddings across
  both gluing seams. Openness uses the full quotient preimage for every
  open source subset. `GlobalPlumbingInteriorCharts` and
  `GlobalPlumbingInteriorAtlas` prove coverage by four actual charts and
  construct a real four-dimensional `ChartedSpace` on that interior's
  original subspace topology. Smooth chart compatibility and a rounded
  boundary structure are not asserted.
* `PinchedConvexQuotient` and `GlobalPlumbingOpenCore` handle the actual
  noncompact open core. Its quotient topology is proved by open-target
  restriction of the compact core quotient, with explicit source and
  target homeomorphisms. Restricting the actual global deformation to the
  interior then gives the actual open four-manifold a circle homotopy
  equivalence whose inverse is its actual marked connector circle. No
  compactness of the open disk, or `S¹ × ℝ³` homeomorphism, is assumed.
* `GlobalPlumbingBoundaryDefs` presents the actual complement of the open
  interior by the actual quotient of its two compact boundary pieces.
  `GlobalPlumbingBoundarySeam` constructs genuine open boundary seam
  embeddings from an annulus times a normal circle. The normal-radius
  equality is forced by actual boundary membership, not assumed for
  arbitrary boundary points. `LocalPlumbingBoundary` gives an explicit
  open-interval-times-two-circles parametrization through the concave local
  corner and proves its inclusion in the whole boundary is open.
* `GlobalPlumbingBoundaryLoop` constructs an actual boundary loop using
  radial local pieces, the signed case's necessary phase half-turn, and an
  outside segment. Exact quotient collisions prove its circle map is a
  closed embedding, with only the interval endpoints identified.
  `GlobalPlumbingCircleCoordinate` constructs an explicit coordinate on
  the whole actual compact space: zero on the entire local block and a
  clamped real-part formula on the outside. `GlobalPlumbingBoundaryGenerator`
  computes the composite on the actual boundary circle and proves it
  homotopic to circle negation. Since the coordinate is itself a proved
  homotopy equivalence, the actual boundary circle's inclusion is a
  homotopy equivalence. Filling it therefore kills the whole old space's
  map. This is a proved generation statement, not a generator input field.
* `BoundaryPhaseCoordinates`, `BoundaryLocalFlowbox`,
  `BoundaryPortFlowbox`, and `BoundaryOutsideFlowbox` now construct actual
  real angular coordinates and actual three-dimensional open product
  charts, including the signed local joins and both port L-corners. Their
  zero sections have exact identities with the original actual path pieces;
  the outside compact middle subarcs have uniform positive transverse width.
  `BoundaryGeneratorNeighborhood` proves that the actual union of four
  chart ranges is open in the existing boundary, contains the whole original
  circle, and has a real three-dimensional atlas on its original topology.
  `BoundaryLocalTransition` computes the actual full transverse signed low
  overlap, its exact physical reconstruction, range and inverse coordinates.
  `BoundaryOutsideTransition` constructs an actual high-overlap homeomorphism
  with both inverse formulas and equality of the actual boundary maps/images.
  These are not only central-line equalities, but these older transitions
  can mix longitudinal and transverse coordinates. Their standalone results
  do not by themselves imply a periodic product.
* `ParametricCirclePasting`, `BoundaryPeriodicLocal`, `BoundaryPeriodicOutside`,
  and `BoundaryPeriodicFamily` now construct a different actual joint periodic
  transverse map with both whole parameter faces equal. The actual outside
  Bezier family has a proved common positive width and nondegenerate central
  planar derivatives. `BoundaryPeriodicCore` proves its actual central circle
  is a closed embedding, and `BoundaryPeriodicGenerator` proves that same
  central inclusion into the whole compact plumbing is a homotopy equivalence.
  Actual local and outside inverse charts, circle source charts and the full
  transverse comparisons give local open inverses along both open arcs.
  `BoundaryPeriodicPortInverse` proves shared full face jets, a continuous
  piecewise derivative field and an actual strict inverse-function chart;
  its continuous normal-phase homeomorphism then gives a real 3D port chart.
  `BoundaryPeriodicSeamSource` and `BoundaryPeriodicSeamInjectivity` prove its
  actual full transverse equality to the same periodic map at both joins.
  `CompactCoreTube` and `BoundaryPeriodicDiskRestriction` derive a uniform disk
  restriction from the proved injective compact core and actual local inverses.
  Finally `BoundaryPeriodicTube` discharges all these inverse obligations and
  constructs the actual closed embedding of circle times a positive complex
  closed disk, with open interior image containing the entire actual generator.
  Its final theorem has no tube, local-inverse, injectivity or generation input.
  The product framing still has no comparison with the required zero framing.
* `TowerLimitConnectivity` proves that an actual sequential system of
  **open embeddings** has simply connected limit exactly when its stage
  loops are eventually fillable (assuming stage path connectedness).
  This is not applied to the compact two-dimensional core tower, whose
  transitions are closed embeddings. Genuine four-dimensional thickenings
  and compatible open transitions remain to be constructed.

These are partial geometric and homotopy results. The compact global quotient
now has an actual core and a proved circle homotopy equivalence, and its
specified open interior has a proved four-dimensional topological atlas and
actual circle homotopy equivalence. The compact quotient has not yet been
recognized as a rounded framed four-manifold with boundary or used to
thicken the independent finite two-dimensional core tower. The actual boundary
solid torus about a proved embedded generator now exists; its required zero
framing and genuine recursive four-dimensional stages remain missing.
The unimplemented steps and source
distinctions below still apply. Independent semantic reports are
`kink-normal-chart-semantic-audit.md`, `global-plumbing-semantic-audit.md`,
and `finite-kink-core-tower-semantic-audit.md`. The new actual connections
have additional independent reports `global-plumbing-core-semantic-audit.md`,
`global-plumbing-retraction-semantic-audit.md`,
`plumbing-crossing-chart-semantic-audit.md`, and
`global-plumbing-circle-semantic-audit.md`.
Additional independent reviews cover the new interior, seam embeddings,
complete atlas, general quotient deformation, and actual open-core
application; see `global-plumbing-interior-atlas-semantic-audit.md` and
`global-plumbing-open-core-semantic-audit.md` and the related reports in
the project README. Actual boundary and generator reviews are
`global-plumbing-boundary-seam-semantic-audit.md`,
`local-plumbing-boundary-semantic-audit.md`,
`global-plumbing-boundary-loop-semantic-audit.md`,
`global-plumbing-circle-coordinate-semantic-audit.md`, and
`global-plumbing-boundary-generator-semantic-audit.md`.
The subsequent seven actual flowbox/neighborhood/transition modules have
independent reports `boundary-phase-coordinates-semantic-audit.md`,
`boundary-local-flowbox-semantic-audit.md`,
`boundary-port-flowbox-semantic-audit.md`,
`boundary-outside-flowbox-semantic-audit.md`,
`boundary-generator-neighborhood-semantic-audit.md`,
`boundary-local-transition-semantic-audit.md`, and
`boundary-outside-transition-semantic-audit.md`. The next geometric inputs
are compared in `periodic-boundary-tube-assembly-gap.md`; it is read-only API
research, not a completed tube theorem.

## What Theorem 2.1 actually proves

Primary source: Michael H. Freedman, *The topology of four-dimensional
manifolds*, JDG 17 (1982), 357–453. [Original scan](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf).
The local copy is `research/sources/freedman1982.pdf`, SHA-256
`e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`.
Printed pages 376, 380, and 381 were checked against rendered scan pixels,
not only OCR. They are PDF pages 20, 24, and 25 respectively; page 1 of the
PDF is printed page 357.

Theorem 2.1, printed p.381: “The interior of any CH is diffeomorphic to R⁴.”
Its proof does **not** identify the attaching-region pair. Its logical steps
are these:

1. **Actual finite construction.** A kinky handle is obtained from an
   ordinary two-handle by finitely many signed self-plumbings away from
   the attaching region (p.375). As an absolute smooth manifold it is a
   finite boundary connected sum of `S¹ × D³` (p.376). Its marked attaching
   region carries specific framing data, rather than an arbitrary solid
   torus marking; pp.376–377 distinguish the zero framing from the
   framing inherited naively from the plumbing quotient.
2. **Every kink is addressed at the next stage.** The recursive definition
   attaches kinky handles to the standard simple linking circles of the
   preceding stage's one-handles, with zero framing (p.378). The cores
   of those new handles give actual continuous null-homotopies of the
   corresponding old fundamental-group generators. An immersed disk
   is enough to kill a loop homotopically; it need not be an embedded
   Whitney disk.
3. **Finite towers become absolute one-handlebodies.** The one/two-handle
   cancellation discussed on pp.379–380 cancels the older one-handles
   against the next layer's two-handles. The remaining terminal-layer
   one-handles give a finite graph spine. This graph is distinct from
   the immersed two-dimensional union of disk cores described on p.379.
   The latter is not a codimension-three engulfing target in dimension
   four.
4. **The genuine limit and trimming.** On p.380 Freedman forms
   `T_n^- = int(T_n) ∪ ∂^-T_n` and takes their direct limit; the
   non-attaching part of the finite-stage boundary is removed. On p.381
   he trims open collars to obtain a nested exhaustion `H_n` of the
   interior by interiors of finite one-handlebodies, with the inclusion
   `π₁(H_(n-1)) → π₁(H_n)` zero. Collars and compatible stage maps are
   part of this geometry. Arbitrary closed finite stages with a final
   topology are not automatically this open smooth manifold.
5. **Engulf and thicken.** Smooth engulfing of the preceding finite graph,
   with its null-homotopy in the next stage, and compression of its
   regular neighborhood provide an actual smooth four-ball between
   successive exhaustion pieces. This is the content behind the terse
   factorization in p.381, not a consequence merely of homology
   vanishing or of a strong deformation retract.
6. **Compatible ball exhaustion.** Choose the four-balls with each
   previous ball in the next ball's interior. The last step constructs
   compatible smooth Euclidean coordinates on the nested union. One
   cannot obtain this by taking arbitrary unrelated ball
   parametrizations and declaring their direct limit to be Euclidean.

The proof's control at this stage is finite-stage support/containment:
the old graph's homotopies lie in a specified later finite stage, and
compact sets eventually lie in a stage. Theorem 2.1 does not invoke the
later metric diameter decay of the Shapiro–Bing construction, nor a
diameter-controlled disk-embedding theorem. A formal proof may choose a
cofinal subsequence of stages rather than insist on consecutive indices.

## Existing APIs that really help

All paths below are under `differential-geometry/DifferentialGeometry/`.
The declarations were read with their hypotheses; this pass did not run a
new large build or claim new axiom audits of these candidates.

| Genuine obligation | Available implementation | Exact use and remaining boundary |
|---|---|---|
| Ordinary two- and one-handles | `Topology/Handle/Defs.lean`: `StandardHandle k l = ClosedCell k × ClosedCell l`, `AttachingRegion`, `AdjunctionSpace`, core and attaching inclusions | Raw products and actual quotient attachments. There is no self-plumbing or kinky-handle constructor here. |
| Actual finite attachments in an ambient space | `Handle/Attachment/Basic.lean`: `adjunctionHomeomorphUnionImage` | Requires actual attaching coherence, a continuous injective new handle, disjointness away from the attaching region, a closed old piece, and Hausdorff ambient space. These are geometric gluing obligations, not conclusions that a desired model may assume for free. |
| Algebraic topology of ordinary attachments | `Handle/Attachment/Comparison.lean`: `handleCellAdjunctionHomotopyEquivUnder` | Compares a thick handle attachment to its core-cell attachment under the original base, for the specified `coreProjectionAttachingMap`. Useful for the generator-relator calculation once the actual attaching maps have been reduced to this form. It is a homotopy equivalence, not cancellation by diffeomorphism. |
| Elementary thick-handle contraction | `Handle/Retraction.lean`: `coreRetract`, `attachingSphereRetract`; `Handle/Pair.lean` | Actual strong deformation retracts and preserved attaching regions. They do not produce an invertible ambient compression of a graph regular neighborhood. |
| Smooth cancellation | `Topology/Morse/Cancellation/FirstCancellation.lean`: `exists_cancel_pair`, `exists_cancel_pair_strip_of_isCancellingPair` | These operate on an actual smooth `MorseStrip` / `isCancellingPair` with a gradient strip and the unique transverse connecting-orbit conditions. A Kirby diagram whose attaching circle crosses a belt sphere once still needs its Morse realization and the bridge to these hypotheses, or a direct explicit cancellation diffeomorphism. |
| Open direct limit and compact control | `Topology/DirectLimit/Basic.lean`: `SeqSystem.ofSucc`, `incl_isOpenEmb`, `iUnion_range_incl`, `compact_subset_range`, `exists_compact_stage_representation` | Excellent direct reuse once the true tower interiors and their open embedding maps have been built. In particular compact loop images and null-homotopy images have actual finite-stage representatives. |
| Smooth limit | `Topology/DirectLimit/Manifold.lean`: `SmoothSeqSystem.ofSucc`, `SeqSystem.instChartedSpaceLim`, `SmoothSeqSystem.instIsManifoldLim`, `contMDiff_incl` | Inputs are smooth finite stages and transition maps with smooth inverses on their open images. It then constructs a smooth limit; it does not assert the limit is Euclidean. `SeqSystem.sigmaCompact` and `SeqSystem.t2Space` also transport these properties. |
| Four-dimensional graph engulfing | `Topology/Engulfing/NewmanTheorem.lean`: `relative_newman_at M 4 1 2` | The proved codimension condition is `p + 3 ≤ n`, so a graph (`p = 1`) is allowed at `n = 4`. There is no need to misuse the separate high-dimensional sphere theorem, whose `5 ≤ n` remains essential. |
| Local graph chart input | `Engulfing/Newman/Data/NewmanLocalData.lean`: `AdaptedPiecewiseLinearChart`; `NewmanGlobalData.lean`: `hasAdaptedPiecewiseLinearCharts`, its refinements; `NewmanMembranePreparation.lean`: `hasAdaptedPiecewiseLinearCharts.cone_membrane` | These require actual local affine formulas for the fixed graph and local injectivity. Construct them from a concrete handlebody graph embedding and explicit charts/subdivisions. Merely knowing the manifold has smooth charts does not provide those affine graph formulas. |
| Controlled membrane construction | `Engulfing/Simplex/ConeAttachment.lean`: `exists_face_cone_membrane`, `exists_vertex_cone_membrane`; `NewmanMembranePreparation.lean`: `exists_newmanPreparedMembrane` | The existing construction uses ambient sphere null-homotopies and null-homotopies inside the initial open set. For a graph the relevant dimensions are S⁰ and S¹; no S² general-position engulfing is licensed in dimension four. |
| Supported extension and finite composition | `Engulfing/Simplex/PartialChartEngulfing.lean`: `exists_partial_chart_extension_fixed_outside`; `ProtectedPolyhedron.lean`: `exists_protected_engulfing_of_complement`; `EngulfingSequence.lean` | These assemble already justified local moves and compact support. The finite composition theorem explicitly assumes its geometric steps. |
| Smooth disk compression/extension | `Handle/Isotopy.lean`: `exists_compact_ambient_isotopy_closedCell_dilation`; `Manifold/PartialDiffeomorph/IsotopyExtension.lean`: `exists_isotopy_extension_of_isCompact` | Useful pieces after a concrete smooth model isotopy exists. The latter conjugates an existing compactly supported ambient isotopy through a partial diffeomorphism; it is not a homotopy-to-isotopy theorem for a graph. |
| Shells between already parametrized smooth balls | `Topology/Manifold/NestedBallShell.lean`: `exists_smooth_nestedBallShell_parametrization` | Requires two actual partial diffeomorphisms and actual nested ball images in Euclidean space; returns the shell parametrization. Potential input for compatible exhaustion coordinates, not proof that a finite tower is a ball. |
| Gluing limit coordinates | `DirectLimit/Basic.lean`: `SeqSystem.lift`, `continuous_lift`, `continuous_iff_incl` | Directly useful once stage coordinate maps agree. Injectivity, surjectivity, continuity of the inverse, and compatibility must still be proved. A general nested-ball-union-to-Euclidean theorem was not found in this search. |

## Two important interface traps

### The ambient space of Newman is not a finite tower

`NewmanConnectivity M U 1` has the following substantive requirements:

* `U.Nonempty`;
* every S⁰-map and S¹-map into **all of M** is null-homotopic;
* every S⁰-map into `U` is null-homotopic.

An `H_n` is generally a positive-genus one-handlebody, so its fundamental
group is not zero. The vanishing of the inclusion from `H_(n-1)` does not
supply this `NewmanConnectivity H_n U 1` instance. This is an actual mismatch,
not an omitted instance argument.

There are two honest implementation choices:

1. Adapt the lower membrane/engulfing proof to the particular controlled
   null-homotopy of the graph in the next finite stage. This is closest to
   the precise factorization printed on p.381, but the existing global
   connectivity field cannot simply be filled with that weaker statement.
2. First construct `V = int(CH)` and prove it is simply connected: a loop
   image is compact, hence lies in one stage; retract it onto that stage's
   explicit graph, then use the next stage's actual generator-killing
   disks. Apply the existing Newman theorem in `V`, with a nonempty initial
   chart `U`. The resulting compact ball is in some further stage by
   `compact_subset_range`. This weaker finite-stage index control suffices
   for a cofinal ball exhaustion.

For option 2, use an actual finite graph complex `K`, set the fixed and
target subcomplexes equal to `K`, and take obstacle `∅`. Then fixed
injectivity and the local affine charts must be proved from the graph
embedding. The result has `g = f` on the entire target, so it engulfs the
actual graph, not a nearby replacement graph. Face cardinalities are at
most 2, hence satisfy both the target and source dimension bounds for
`(n,p,q) = (4,1,2)`; the initial decomposition may put all of `K` in the
uncovered part. This is a specific plausible consumer of a proved API,
not a completed Lean assembly in this report.

### The short chart-polyhedron wrapper would be circular here

`exists_protected_chart_polyhedron_engulfing` assumes
`j : ℝⁿ → M`, `IsOpenEmbedding j`, and a target `j '' K.space`.
`exists_cell_engulfing_retaining_compact` additionally assumes a homotopy
sphere ambient equivalence and an already available initial containing
chart. Neither says that an arbitrary finite tower graph lies in a chart.
Putting the entire genuine graph into the required global `j` is already
an essential part of the conclusion being sought. Use the general Newman
problem with **local** affine graph charts instead.

Also, the Newman conclusion is a `Homeomorph`, not a `Diffeomorph`.
This supports a topological version of the interior conclusion. It cannot
certify Freedman's stronger smooth Theorem 2.1 without a separate smooth
graph engulfing / homotopy-to-isotopy argument and smooth thickening.

## Minimal genuine development sequence

The useful next increment is the actual one-kink pair and its next-stage
generator-killing disk, not a structure containing all future conclusions.

1. **One signed plumbing model.** Construct the two polydisk plumbing
   charts of `StandardHandle 2 2` and their signed coordinate
   interchange, with plumbing ports away from the original attaching
   region. Prove the quotient/glued space is Hausdorff and has the actual
   smooth charts, corner rounding, marked attaching solid torus and
   specified zero framing. Record the actual immersed core disk and its
   double point. An alternative is an explicit zero/one-handle model
   with the correct Whitehead-type attaching curve; then that curve and
   its framing must be given by actual maps. An unmarked arbitrary
   `S¹ × D³` with a decorative integer is not the kinky pair.
2. **Finite plumbing and real recursive tower.** Use finite signed
   branching data to attach one child at every actual terminal kink
   loop, with explicit framed attaching embeddings and disjointness.
   Keep the original attaching collar disjoint from later operations.
   The tree indexes this construction; a tree alone is not a
   four-manifold. Build the transition embeddings, rather than assume
   that an arbitrary sequence of manifolds realizes a Casson handle.
3. **Prove the two finite-stage geometric invariants.** Construct the
   absolute one-handlebody normal form (with the required actual
   cancellation maps), its finite embedded graph spine and its local
   charts. Prove that the next stage kills each generating loop using
   the actual child core disks, and deduce a null-homotopy of the graph
   inclusion by contracting a maximal tree and filling the finitely
   many remaining loops. The one-handlebody normal form and generator
   death are lemmas about the constructed tower, not tower definition
   fields.
4. **Form the interior limit using `SeqSystem`.** Prove the actual
   interior transition maps are open embeddings, with their smooth
   data, then instantiate the existing limit machinery. Use compact
   stage representation to prove simple connectivity of the interior.
   This needs no CW/Whitehead theorem and does not assume the interior
   contractible or Euclidean.
5. **Engulf the real graph, then its compact thickening.** Assemble the
   specific graph Newman consumer described above. Separately prove
   that a compact subset of the actual zero/one-handlebody can be moved
   into any open neighborhood of its graph spine by an invertible
   supported move. This requires the regular-neighborhood geometry:
   `coreRetract` supplies a homotopy, and cannot be treated as such a
   homeomorphism. Once proved, engulfing the spine and applying this
   compression produce a genuine chart ball containing any prescribed
   compact subset of the tower interior. To obtain nested balls, at
   each step include the preceding compact ball in that prescribed
   compact set; pointwise preservation of the preceding ball by each
   intermediate move is not necessary for final containment.
6. **Construct compatible exhaustion coordinates.** Turn the cofinal
   actual flat/smooth ball family into a nested sequence with collars,
   choose compatible coordinates using shell/ball extension tools, and
   use the existing limit lift API. The topological version may use
   Alexander boundary extension. A claim of a smooth diffeomorphism
   requires the corresponding smooth compatibility proof.

None of the following is an acceptable constructor field for the raw
Casson-handle model: “interior is R⁴”, “every compact set lies in a cell”,
“all finite cores engulf”, “a nested ball exhaustion exists”, or the
standard attaching-pair homeomorphism. These are outputs of steps 3–6 or
of the later deep standardness proof. It is legitimate to store the
chosen finite plumbing ports, signed coordinate gluing maps, smooth
embedding proofs and framing data that specify the actual construction.

## What this route does not give relatively

Deleting the attaching region loses its embedding and peripheral data.
An abstract homeomorphism `int(CH) ≃ₜ ℝ⁴` does not determine an extension
over the attaching boundary, much less an extension equal to a
preassigned marking on its collar. The marked standardness statement is
Theorem 1.1 on printed p.361; Addendum A there supplies smoothness on an
attaching collar. Freedman explicitly postpones its proof until the end
of §6, with Theorems 8.1 and 9.1 still needed. It does not follow from
Theorem 2.1 alone.

The zero-framing requirement remains essential for the relative proper
homotopy/end data: the paragraph following Theorem 2.1, p.381, explains
the framing obstruction in the end fundamental-group system. The signed
plumbing data may be inessential for the absolute one-handlebody type,
but they and the marked attaching data cannot be erased from a model
intended for pair standardness, controlled re-embedding, or replacement
inside another manifold.

Finally, this genuine CH interior route would not itself create Casson
handles inside the benchmark puncture. Casson's embedding theorem,
relative smoothing, and the later recognition/product argument remain
separate obligations. This report identifies reusable entry points and
the smallest actual geometric constructors still missing; it does not
assert a completed CH core or completed four-dimensional Poincare proof.
