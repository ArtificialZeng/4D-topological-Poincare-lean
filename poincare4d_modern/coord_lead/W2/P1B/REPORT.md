STATUS: REDUCED (2 residuals: P1BHeight2CoreCapSeparationV3, P1BSeparatedGeometricTowerAssemblyV3)

# Current acceptance (V3 adopted; third V3 reduction 14:23 UTC)

The new split isolates the actual first-layer geometry from downstream
assembly. It uses new **proved** mathematics: triple-free selected
cap preparation and geometric thickening of disjoint core+boundary
sets to disjoint locally finite regular full cap frames, preserving
the entire original attaching regions and global core maps/sign sums.

`Core/OAIV3BalancedCapSeparation4D.lean` defines
`P1BHeight2CoreCapSeparationV3 : Prop`, which produces
`V3BalancedCoreCaps Q` with the original bodies and all upper-cap
framed attachments retained. Its output requires pairwise disjoint
core + full boundary sets across **all dependent Whitney/cap labels**,
finite transverse self-only crossings, no triple points, sign sum zero
(A8 balanced layer), complete body/dual/exterior clearance and actual
control in N₀. The first residual no longer produces towers or discs.
BKKPR Lemma 17.7 supplies the mathematical mechanism after height
raising to 3 (Prop. 17.3); geometric implementation still missing.

`Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean` defines
`P1BSeparatedGeometricTowerAssemblyV3 : Prop`: downstream four-level
tower and collar assembly, with the actual separated balanced regular
cap family, pairwise disjoint full frames and LF already supplied.
It is no longer responsible for first-layer separation or balancing.
Lead decision 12 assigns second-layer geometry to P1C, smooth body
chart to A9, kinky chart to A8 (now CLOSED), assembly to FAB2.
Our ownership remains first-layer geometry, control, meridians and
final acceptance.

```lean
theorem P1BPreparedGeometricTowerAssemblyV3_of_separated
    (hSep : P1BHeight2CoreCapSeparationV3)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3) :
    P1BPreparedGeometricTowerAssemblyV3
theorem hP1B_v3_of_separatedGeometricTowerAssembly
    (hSep : P1BHeight2CoreCapSeparationV3)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3) : hP1B_v3
theorem Poincare4DModern.Accept.p1b_closed
    (hSep : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3) :
    Poincare4DModern.Core.hP1B_v3
```

All directly compile. Exact prints:
```
'Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.hP1B_v3_of_separatedGeometricTowerAssembly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Accept.p1b_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.det_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Logs v3-separated-assembly-build.log, v3-separated-acceptance-build.log,
v3-separated-det-build.log. Joint DET theorem now takes the latest
P1A signature P1ACassonSequentialPendingHyp, P1AWhitneyCompletionHyp_piece,
P1AStage4TorusAttachments_piece, followed by the two listed P1B Props.
All prior reduction theorems remain compiled; no frozen files changed.
No assertion of closure.

# Why V2 was abandoned

Lead decision 5 (11:59 UTC) selects ROUTE 1: genuine geometric transverse
data retained at the handoff, not arbitrary sphere-free capped gropes.
V3 draft compiled and published at 12:09 UTC; P1A SIGN at 12:29 UTC.
Decision 5 adoption is automatic. The active acceptance is V3.

Reasons for the V2 route obstruction:
- FQ 2013 §12.1 Lemma 12.1.1 (p. 248) and BKKPR Ch. 23
  Propositions 23.3–23.5 (pp. 355–358) identify disk embedding in
  arbitrary height-2 capped-grope neighborhoods with the unrestricted
  embedding conjecture. A uniform model-only construction of admissible
  OAI towers entirely inside those neighborhoods would solve that
  conjecture by the checked fill_tower_disk. Height raising alone cannot
  justify such a producer.
- BKKPR Prop. 17.8 (pp. 244–246) uses ambient nullhomotopies of double-point
  loops, **and** geometrically transverse capped surfaces with bodies
  near the boundary collar, to tube the nullhomotopies off the grope
  bodies. Our new theorems supply the relative ambient loop-filling
  part and contracted caps; they do not supply the geometric dual.
  The literal OG.transverse_hit is only existence of an intersection
  point, not an isolated transverse hit of degree ±1. A tangency
  (e.g. the plane z=w=0 and graph z=x²+y², w=0 in real coordinates)
  satisfies the point condition without transverse intersection number.
  This refutes that inference, not the whole adopted hP1B_v2.
- OAI TowerFamily.ExteriorCondition and TerminalDisks.exists_resolved_family
  still require meridian lifting plus disjoint meridian supports and work
  in complexTwoSpace. Relative InessentialIn in a larger exterior,
  now proved, does not imply intrinsic InessentialIn V V, or that the
  needed fillings and dual supports lie in one chart. A general small
  set cannot be localized this way: CP¹⊂CP² under constant proper control
  is small and π₁-null yet no ambient Euclidean chart contains it (normal
  Euler number +1 versus 0 for a closed sphere in ℝ⁴).
  This is a counterexample to the naive general inference, not a
  counterexample for the specialized grope carrier.
- A genuine model-neighborhood chart may nevertheless be possible after
  cap separation: FQ §12.2.3–12.2.4 (pp. 252–254) gives link pictures
  of neighborhoods of capped gropes/towers with intersections confined
  to individual final caps, as subsets of D⁴. That is not a theorem
  currently formalized for the selected OG/G_W; it is a finite
  regular-neighborhood recognition problem, not skyscraper standardness.
- V2 universally quantifies over OG/G_W, unlike the internal arbitrary-OG
  P1A residual changed in lead decision 4. I cannot legally restrict
  hP1B_v2 to P1A's newly prepared output or add transverse/collar
  hypotheses to it without a lead decision. The existing reductions
  preserve V2 precisely and do not assert falsity of V2.

## Compiled intermediate geometry (up to 13:56 UTC)

- BKKPR17_18CapArcCorePushDown4D: three new actual geometric theorems
  (subagent oai_stage_audit): `SmoothCap4D.exists_zeroSheet_openChart`,
  `...exists_pushDown_coreCrossing`, `...exists_pushDown_smoothCap_coreCrossing`.
  They construct the local regular injective arc chart around actual
  target-cap core from compactness/no-self, route a smooth arc around
  finite bad parameters to a selected cap boundary, extend beyond it,
  remove exactly the one intersection by the normal-preserving slide,
  fix protected Z and keep the moving cap's entire framing in N.
  No postulated arc chart. The exit is beyond the cap boundary; still
  need route into correct parent stage and tube off its core. Log
  v3-arc-core-push-build.log, standard three axioms.
- BKKPR17_18IteratedCorePushDown4D:
  `SmoothCap4D.exists_pushDown_allSimpleCoreCrossings` iterates by
  cardinality of the actual finite intersection image, produces
  one composed relative smooth ambient diffeomorphism and moving cap,
  all simple core intersections with fixed target gone, exact framing
  and core image transport, original attaching boundary and protected Z
  fixed, N invariant. Still not body/cap-thickening separation.
  v3-iterated-core-push-build.log, standard three axioms.
- OAIRootBasePaths4D (subagent v3_interface):
  `isPathConnected_strictRootPuncturedBase`,
  `exists_disk_of_boundary_annulus`, and
  `P1BGeometricHandoffV3.exists_strictBaseMeridianFill`: paths in actual
  strict punctured root base, exact radial disk/annulus pasting, all
  small positive-radius root meridians at any clear base point fill in
  N₀ avoiding root core and all higher thickenings. Does not force
  avoidance of old protected closed collar or whole root thickening.
  v3-root-paths-build.log, standard three axioms.
- OAIRootBaseGuideDisc4D: `exists_rootBaseGuideDiffeo` (same subagent)
  real global smooth planar diffeomorphism mapping closed unit disk
  into strict punctured base minus finite prescribed set and taking
  two interior marked points to any two distinct clear base points.
  This uses existing relative smooth strip avoiding all puncture
  disks; full regular framed guide disk next. v3-guide-disc-build.log.
- OAIBasisFramedTransport4D (subagent model_route) now builds:
  explicit smooth regular injective native 4D chart over the
  core-to-offset transport annuli, exact original full framing at
  source radius 3/4, exact axes at radius1, entire closed transport
  strip in torus domain. All seven axioms prints are standard.
  Under lead decision9 this is now handed to A9; no more model body
  overlap here. v3-basis-framed-transport-build.log.
- OAITower_NonVacuity4D (subagent model_route):
  `oaiInwardTower_singleton_nonvacuous`, concrete bounded C² chart,
  Unit-indexed family, identity attaching germ, nonempty actual disk
  support with origin in interior, Admissible and literal HasLevels
  Tower.cappingPattern. **Genus-zero stage**, so remaining levels
  vacuous, explicit statement records this. This is literal inhabited
  chart/tower data, not a positive-genus depth-four tower witness.
  v3-nonvacuity-build.log, standard axioms. P1A/A3 building actual
  nonvacuity of V3 transverse geometry in parallel.
- OAIRegularDualLatitudeCap4D: `puncturedSphereCap_injective_v3`,
  `puncturedSphereFramedMap4D_regular`: actual global regular smooth
  framed complementary stereographic disk of any given regular
  framed sphere (maps literally original normal fibres); uses
  sphereHemisphereMinus_bijective_coord, exact fderiv chain rule.
  v3-regular-latitude-build.log, standard three axioms. Actual V3
  latitude cap producer being compiled with boundary embedding and
  root-core avoidance; not claiming round root normal meridian.

**Active hardest pieces:** cap extensions to native parent core,
successive relative cap push-down into the parent, then genuine tubing
and height-raising + symmetric contraction, including the signed
self-intersection calculation. Root strict-base tubing is now fully
compiled and iterated (see the new progress section). Root torus hits,
upper parent hits, and full separation/balance still need geometry.

# Continuation 2 — V3-to-tower lemma chain

**V3 DRAFT / PROVED consumer** (12:09 UTC): `P1BGeometricHandoffV3`,
`hP1A_v3`, `hP1B_v3` and
`twoScaleGenuineSmoothCInfDETStatement_of_v3`, in
`Core/TwoScaleProp16InterfaceV3_4D.lean`; log
`v3-interface-build.log`. Only the standard three axioms. The draft
retains every V2 field; P1A SIGN at 12:29 UTC. The V3 acceptance has
compiled, with the strictly reduced geometric assembly residual.

The following is the selected-witness chain, **not** a list of new
hypotheses inserted into the DET interface.

1. **PROVED:** relative exterior inessential neighborhoods, local
   finiteness and body-avoiding upper contractions. Use the compiled
   theorems in OAIControlledInessential4D, OAIControlledCapPreparation4D,
   and BKKPR17_18ControlledGropeContraction4D below. They also apply to
   V3 by forgetting the extra record.
2. **PARTLY PROVED:** use the actual transverse patch for geometric meridians,
   not merely trivial ambient holonomy. Attack: the punctured dual
   sphere admits a stereographic chart, so its meridian loop fills
   avoiding the root core and all higher bodies, caps, foreign bodies
   and protected collar. A subsequent relative disk/collar construction
   must avoid the full thickening and provide simultaneous framed
   supports. No claim that a continuous core-avoiding filling is already
   that stronger object.
   PROVED: `exists_puncturedSphere_meridianFill` and
   `P1BGeometricHandoffV3.exists_rootMeridianFill`, in
   OAIGeometricMeridianFilling4D.lean. Both compile with only the
   standard three axioms (v3-meridian-build.log). The latter constructs
   the exact meridian of radius one in root normal coordinates with
   all the core-level avoidance properties listed above.
   **Stronger PROVED:** OAISpherePatchExterior4D.lean:
   `exists_spherePatchExteriorFill` retracts a punctured-sphere disk
   away from the whole open patch by invariance of domain and closed
   pasting. `P1BGeometricHandoffV3.exists_rootMeridianExteriorFill`
   and `...exists_parallelMeridianExteriorFills` give the entire
   continuous framed meridian disk family across the root patch. Each
   slice's range intersects the ENTIRE grope body only on its specified
   attaching meridian; all other avoidance and N₀ interior control hold.
   Interior domain points mapping back onto the attaching meridian are
   not excluded yet, nor are immersion/embeddedness and pairwise
   separation asserted. v3-patch-exterior-build.log, standard axioms.
   **Proper fill PROVED:** `SmoothModelSurfaceStage4D.exists_normalMeridianBand`
   (OAIRootMeridianCollar4D) extends the actual root base chart across the
   normal meridian and proves the full thickening in that chart equals the
   closed inward radial half. `...exists_rootMeridianProperFill`
   (OAIRootMeridianPush4D) takes an image-relative fill and pushes all
   interior-domain contacts strictly out along this chart (relative
   boundary, controlled open room, closed-pasting proof).
   `P1BGeometricHandoffV3.exists_properParallelMeridians`
   (OAIV3ProperMeridians4D) applies it to actual V3: each normal
   meridian at each root patch offset has continuous disk with open
   interior disjoint from the ENTIRE closed body, all range avoids
   all foreign closed bodies, all caps, obstacleWExt and old collar,
   stays in interior N₀. This uses local finiteness to choose safe open
   room. Proper disk fillings, but not yet regular/disjoint.
   Logs v3-root-band-build, v3-root-push-build, v3-proper-meridians-build.
3. **PARTLY PROVED:** height raising and separation of first caps. Attack:
   inspect BKKPR Prop.17.8 case (2), which first uses a height-(n+1)
   grope and sequential contraction (Lemma 17.7). For n=2 this requires
   height 3. The existing formal height-raising theorem assumes the
   raising operation, and the existing sequential contraction assumes
   its disjoint capList and charts; neither proves the local operation.
   Individual cap transversality is available in PushOff4D; the
   finite-family perturbation is now compiled in BKKPR17_18FiniteCapPerturbation4D;
   actual triple-free preparation and whole-cap normal thinning now compile too.
   These address general position and thickening, NOT separation or balance. Need to realize geometric
   parallel push-offs/tubing (or a different OAI upstream construction)
   preserving the actual marked collars.
   PROVED new BKKPR17_18Height2TransverseCopies4D (lane subagent
   oai_stage_audit, compiled 13:21 UTC):
   `SmoothModelGrope4D.exists_heightTwo_transverse_copies` uses real
   puncturedSphereLikeGrope and parallelCopies operations on the
   actual root outlet. For any finite m, constructs controlled
   transverse punctured height-one grope, local meridian cap mother
   and m parallel copies with pairwise-disjoint bodies and meridian
   framings; their cap carriers lie in the original child cap
   carrier. Full cap/seam disjointness is proved, not postulated.
   `SmoothModelHeight2Grope4D.toSmoothModelGrope2_carrier_subset`
   permits invocation on the selected model. These remain the
   pre-tubing geometry; caps of different copies may intersect.
   PROVED BKKPR17_18SingleCrossingPushDown4D:
   `exists_singleCrossing_pushDown_of_flatArc` moves one crossing of
   the moving core to an exterior endpoint of the fixed target
   within a specified flat arc chart, and proves the exact equality
   of intersection sets after removal of that one crossing, using
   normal-coordinate preservation of the slide diffeomorphism. It
   fixes a protected set and maps each control set into itself.
   `SmoothCap4D.mapDiffeoRel_image_eq` gives actual cap image transport.
   Arc chart producer from concrete cap under development.
   PROVED: the finite-family perturbation induction isolated and repaired
   as `exists_family_transverse_caps_v3` in
   BKKPR17_18FiniteCapPerturbation4D.lean. Fixes a full outer collar,
   preserves the assigned open-base-fiber supports; finite self/mutual
   transverse intersections. v3-cap-perturbation-build.log, three
   standard axioms. Not yet separation or triple-free.
   PROVED BKKPR17_18Height2CapFamily4D:
   `Height2CapIndex`, actual height2CapBoundary/Disc/SmoothCap,
   pairwise disjoint attaching full boundaries, open body avoidance,
   and `exists_height2_transverse_caps` (dependent index reindex
   of actual cap family): all original cap collar data preserved.
   PROVED OAIV3ControlledCapPerturbation4D:
   `P1BGeometricHandoffV3.exists_preparedTransverseCaps` produces
   each actual V3 packet, with all cap images in N₀, all open fibres
   clear of all locally finite bodies and exterior obstacles, full
   images avoid foreign bodies and all framed V3 duals. No pairwise
   geometric cap separation yet; finite pairwise intersections are
   generic within each grope.
   PROVED OAIControlledTransverseFactory4D:
   `exists_controlled_heightTwoTransverseCopyFactory` shrinks N₀ by
   the union of closed foreign bodies, obtains actual finite transverse
   copy choices at every handle and every finite m therein; exact
   `HeightTwoTransverseCopyProperty` proved, not a hypothesis.
   These are supplied to the new acceptance residual.
4. **PARTLY PROVED:** controlled second-layer discs on double-point loops,
   pushed off the bodies and first caps. Attack: OG's controlled
   nullhomotopies give continuous fillings in the relative exterior.
   They do not necessarily stay in the original tiny N₀ (the fill
   radius is larger), or avoid other layers. Use anchored control-radius
   chains and separated support enlargement A, not a false intrinsic
   filling in N₀. Prop.17.8 p.248 allows mutual intersections of the
   second-layer caps; OAI Admissible does not. Need separation, or use
   TerminalDisks.exists_resolved_family with actual inessential
   neighborhoods and disjoint meridian supports.
   PROVED: OAIControlledMeridianFills4D.lean,
   `exists_controlled_starFills` and
   `exists_secondLayer_controlledFills`. For any family of actual
   loops in N₀ and the exterior, each fills in the exterior, and the
   union of N₀ with all filling images is ε_T-small (strictly below
   the needed ε_int). v3-fill-control-build.log, standard axioms.
   These fillers are not yet pushed off the grope or mutually separated.
5. **MISSING:** two body stages as OAI marked surfaces in a model chart.
   Attack: current smooth body models furnish open embedding charts
   of punctured disk and handles plus seam equality; the existing
   attachments use disjoint normal offsets whereas OAI outlets are the
   core torus axes. Use collar transport to the marked axes and
   smooth seam charts, then OAI
   TowerStage.FramedAttachments.exists_assembled_stage. Do not assume
   an arbitrary ambient control ball has a Euclidean chart. The
   dictionary/kinky-disc model neighborhood extension is assigned
   separately to A8 by the lead; not duplicated here.
   PROVED by lane subagent model_route: OAIHandleSitesBridge4D
   defines the actual finite OAI HandleSites (half native puncture
   radius, otherwise adjacent closed doubled disks touch), exact
   site/Fin bijection and punctured-core disk membership.
   PROVED `exists_oaiHandleSites_halfRadiusReparam` in
   OAIHandleSitesReparam4D constructs an actual smooth global
   diffeomorphism from the half-radius OAI disks to the native
   punctured base, affine on each closed site, fixed for ‖u‖≥7/8,
   precise closed-ball/puncture/sphere equivalences.
   PROVED OAIBasisCoreTransport4D constructs explicit embedded
   normal transport annuli from the native offset circles to the
   root torus zero section, with exact intersecting endpoints,
   no other intersections, no inter-site intersections.
   v3-handle-sites-build, v3-site-reparam-build, v3-basis-transport-build
   logs standard axioms. Full 4D transport chart being compiled next.
   PROVED OAIRootBaseMeridianTransport4D (subagent v3_interface):
   `SmoothModelHeight2Grope4D.strictBase_core_and_higher` and
   `...exists_strictBaseMeridianTransport` construct actual annuli
   along any path in strict punctured base and interpolate positive
   normal radii, avoiding root core and all higher-stage thickenings.
   This is core-level meridian propagation. Does not automatically
   avoid the old protected collar.
6. **PARTLY PROVED:** common fixed product collar of the assembled model
   with the original boundary. Attack: V3 gives the smooth regular
   extension of the actual closed collar and a parametrized inward
   identity (including the puncture-normalizing reparametrization).
   The compact injectivity inverse-function theorem gives its open
   coordinate chart. The remaining equality with the assembled first
   stage has to be checked on an inward annulus.
   PROVED: `P1BGeometricHandoffV3.exists_openCollarChart`, in
   OAIV3CollarChart4D.lean. The actual regular collar extension is
   diffeomorphic on an open neighborhood of the whole closed annulus,
   inverse coordinates exactly `handleToEuc4 p.1` on the collar.
   v3-collar-build.log, standard three axioms only.
7. **PROVED once the model and collar are given:** the earlier fixed
   product collar theorem makes arbitrarily thin tubes, OAI tower
   filling provides the flat discs, and the rebased consumer produces
   the exact flat framed output. See OAIFixedProductCollar4D,
   OAIPreparedTowerRealization4D and the vendor bridges below.

Verified OAI reading (ResolvedStage, ResolutionFraming, ExtendStage,
EmbeddedCaps.exists_towerStage, TerminalDisks.exists_resolved_family):
partially capped stage first axis is an embedded framed cap with the
same boundary germ, no sites; second axis is the outlet and must use
rotation 1. Uncapped both axes are outlets with rotation 1. A resolved
immersed disk has regular immersion with transverse interior double
points of exactly two preimages. Admissible recursively requires child
attaching germ to match the outlet, child interior disjoint from *all*
parent support (including first caps), and pairwise disjoint sibling
interiors, allowing intersecting attaching circles. EmbeddedCaps
requires caps pairwise interior-disjoint and clear of parent surface.
BKKPR Lemma 17.7/Prop.17.8 give a sequential contraction and tubing
mechanism for first/second layers respectively, but the second-layer
mutual disjointness and exact smooth neighborhood/germ data are not
the conclusion of Prop.17.8. Hence the proposed geometric direction is
sound as a program, not already an application of a library theorem.

# W2-P1B — Wave 2 report, continuation 1

The acceptance and joint DET theorem compile with one remaining P1B
hypothesis, now P1BPreparedTowerRealization. Neither is unconditional.

## 1. Interface (published 11:13 UTC; compiled 11:14 UTC)

New Core/TwoScaleProp16InterfaceV2_4D.lean:
- hP1A_v2 : Prop, hP1B_v2 : Prop: the old pair with exactly the extra
  chain-3 radius loss and removal of S_W and its three clauses. All other
  grope, seam, control and separation clauses are retained.
- twoScaleGenuineSmoothCInfDETStatement_of_v2 :
  hP1A_v2 → hP1B_v2 → TwoScaleGenuineSmoothCInfDETStatement re-proves
  the frozen consumer.
- flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2
  re-proves the flat-interior consumer at the rebased scale, including local
  finiteness from properness, collar extension, simultaneous Whitney moves,
  exact boundary, obstacle avoidance and final control.

N3: η₀ := chainControlRadius (chainControlRadius η_fill 3 _) 5 _,
δ_out := chainControlRadius η₀ 2 _. For constant radius 1 the old
producer asks for 1/160 ≤ 1/1920, which is false. Lane P1A subsequently
compiled p1a_old_outerRadius_not_le_rebased in
BKKPR15_16Stage4FineScaleReduction4D.lean. The old full existential
proposition has NOT been disproved by this calculation: it is the known
producer's premise that is false. The requested existing file
BKKPR26_ParallelDETContract4D.lean was absent; we inspected the frozen
interface and BKKPR26_ParallelPillar1BAssembly4D.lean instead.

A4′(i): dropped the separate clean transverse sphere. The old sphere
predicate is not an input to OAI's tower theorem and was not consumed by
the old skyscraper assembly. As audit #3 §4.1 and lane P1A note, the
supposed clean dual of stationary sheet B in the old meridian closure
producer cannot meet B: its framing avoids obstacleWExt, containing
all disc' cores. This is a flaw in that producer, not a disproof of all
possible transverse spheres. Future tower geometry may still use spheres
or meridian-lifting constructions internally; removal of the binder does
not prove those constructions.

## 2. Additional obstructions (machine checked)

The task's informal request that an open chart V⊆N₀ include the attaching
circle at the old seam is impossible. In OuterWhitneyCollar4D.seam_eq the
seam is at radius 1/2. Increasing the radius through (1/2,1] gives a
continuous path in the excluded outer half whose limit is the seam.
New compiled theorems outerWhitneySeam_mem_closure and
no_open_inner_chart_through_old_seam in Core/OAITowerChartObstructions4D.lean.
Thus the chart must either cross the old seam (only the final framed
support avoids the outer half) or take its attaching circle at an inward
parallel seam. Our reduction chooses the latter. Also the literal old and
new binders never assume pairwise disjoint/open/locally finite N₀; only
the body and cap-body cross-index clauses separate those particular pieces.
Cap–cap intersections are permitted. Control diameter is measured under r,
not the ambient metric, and does not imply ambient chartability.

New machine-checked theorem OAIBridge.ambientTowerDomain_not_compact_collar:
if p : AmbientTowerDomain a, then ¬ IsCompact (a i).support for each i.
Proof uses the same initial terminal towers and meridian lifts as
AmbientTowerDomain.exists_tower_family; take W=collarUnion a, K=∅,
L=the allegedly compact collar support, J=Unit, m()=i in the corner-torus
condition. The required torus center is both in its torus image and the
collar's interior support, contradicting disjointness from L.
Therefore simply reinterpreting the compact OG Whitney outer collar (or
a closed compact collar core) as OAI's ambient corner collar is invalid.

## 3. Upstream route and reusable OAI machinery

* Direct model route: prefer height raising/separation inside or near
  the capped-grope model, with a local four-level OAI Tower in an open
  Euclidean chart, then use OAI's verified disc theorem. This is the
  geometry still missing. BKKPR pp. 32–33 explains why cap-double-point
  loops generate capped grope π₁; Prop. 17.3 (p. 241) raises height inside
  a capped grope. Prop. 17.8 (pp. 244–246) introduces ambient homotopies
  and transverse-sphere tubing for the next cap layer. These motivate the
  residual, but are not machine proofs. Project model basis circles
  attach at offset normal fibers and caps are immersed; OAI stage sites
  have outgoing charts on the parent zero section and partially capped
  stages need embedded no-site caps with disjoint interiors. Direct
  field copying is not a valid OAI tower producer.
* Ambient alternative: OAI's CornerTorusCondition.ambientTowerDomain_of_disjoint_collars
  needs open V, intrinsic InessentialIn V V, disjoint collars and
  deleted-sheet corner charts. OG.one_connected_compl_eta only fills
  sufficiently r-small loops in a larger exterior; it does not give
  intrinsic loop filling in an arbitrary coordinate V. The old transverse
  sphere alone does not supply this either. The compact-collar obstruction
  above further rules out naive ambient conversion.
* We nonetheless compiled both useful upstream adapters:
  OAIInwardTowerChart.exists_ofCollaredTower calls OAI's own
  CollaredTower.exists_inward_neighborhood. OAIInwardTowerChart.exists_ofAmbientTowerDomain
  calls AmbientTowerDomain.exists_tower_family Tower.cappingPattern on Unit,
  then the previous constructor. If a valid ambient corner domain is
  proved later, OAI supplies the tower stages without rebuilding them.
* WhitneyDisk.exists_whitney_neighborhoods is not a current matched
  input: it starts with finite families of embedded framed spheres
  with algebraic duality, orientation, SmoothRetract M and a globally
  injective smooth chart on the relevant exterior plus intrinsic loop
  filling. It constructs new Whitney collars rather than the prescribed
  OG.b_W germ. The omitted CompactSpace assumption does not supply the
  other hypotheses.
* No BKKPR Ch.18 skyscraper standardness, Ch.27/28 design, or infinite
  Kirby tower exhaustion theorem is used in the new P1B proof.

## 4. Compiled downstream bridge (part b)

1. Repaired stale OAIBridge.EuclideanCompat by making the chart inverse
   equality explicit in the derivative proof. Repaired the unbuilt
   OAIBridge.LocalTowerDiskFilling by explicit subtype points instead of
   malformed MapsTo.restrict calls and an explicit equality in the
   transported germ. Its existing exists_locallyFinite_disjoint_flat_disks_of_towers
   now builds.
2. A uniform thin tube alone is NOT enough: FlatFramedDiskEmbedding.agrees_boundary
   needs all S¹×D², whereas OAI's SameBoundaryGerm is a germ near
   S¹×{0}; the earlier thin-normal rescaling does not preserve full
   boundary. The new lemma OAIBridge.exists_inward_framed_tube uses OAI's
   CommonExterior.exists_thickening and compactness. It produces
   arbitrarily small positive ρ, maps the whole closed D²×D²_ρ into W,
   maps the open base D²°×D²_ρ into U (including normal boundary), and
   gives pointwise agreement with the attaching chart in the closed
   annular band 1−ρ ≤ |z| ≤ 1+ρ, |w|≤ρ.
3. Core/OAITowerWhitneyBridge4D.lean: the explicit norm-preserving
   Euc2≃ₗᵢ[ℝ]ℂ and normal rescaling are homeomorphic product coordinates.
   Restriction to a closed handle is embedding; the interior image is
   open. Transport through the ambient OAI homeomorphism and chart
   inverse proves thinMap_isEmbedding, thinMap_openInterior,
   thinMap_in_inward.
4. Annular adapter data at every sufficiently small radius are the
   remaining collar geometry, independent of the filling homeomorphism.
   A narrower framed boundary and annulus extend to the prescribed
   full b_W; inner half is parametrized in the OAI attaching chart,
   outer half avoids the transported inward domain. The outer open
   region contains the old OG inner collar. The adapter contains no disc
   or filling homeomorphism. The inward germ gives agreement on the
   narrow boundary and inclusion of the adapter's inner half. For
   outer-half avoidance, every point of the thin handle lies either over
   open base disk (in U) or on the attaching boundary (excluded by
   injectivity of adapter collar). Invoke frozen
   FlatFramedDiskEmbedding.glueOuterCollar, then prove the resulting
   map has full b_W framing and contains old inner collar in its open
   handle interior.
5. OAIWhitneyTowerModel.exists_flat_framed proves the preceding using
   CommonExterior.fill_tower_disk through
   OAIBridge.exists_local_flat_disk_of_openEmbedding_tower. The result
   is an actual FlatFramedDiskEmbedding with range ⊆ A. No compact
   ambient assumption. OAIHeight2GropeReduction4D lifts to arbitrary
   index sets, obtains pairwise disjointness and ε_int control by
   containment, derives obstacle and outer-half avoidance from
   A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ. The rebased consumer handles local
   finiteness via the original Whitney family and properness of r,
   collar extension and final controlled Whitney moves.

## 5. Remaining explicit residual (part a)

The previous P1BLocalTowerRealization : Prop has exactly the hP1B_v2 inputs but
instead of a flat disk family asks for separated supports A at ε_int and
local data OAIWhitneyTowerModel (full declaration below).
Three concrete geometric subproblems remain:
- Controlled height raising/cap resolution and conversion to OAI's
  admissible levels, or the appropriate intrinsic ambient π₁-null corner
  domains instead (the latter requiring genuine deleted-sheet collars).
  Neither producer is currently proved.
- Enclose the towers in open Euclidean coordinate neighborhoods,
  separate supports across indices and control relative to the original
  small N₀/exterior. Current cap/body clauses alone do not construct
  charts. BKKPR height/separation constructions motivate this step but
  no theorem upgrades r-smallness to containment in one chart.
- Annular extension from each inward parallel attaching circle of
  arbitrarily small normal radius to the full OG framed boundary.
  In a common smooth extended product collar this is the usual
  radial reparametrization and positive normal-radius interpolation
  (thin at the new cut, full by the old inner collar). Old hInner_GW
  only asserts set inclusion in first-stage thickening, not a common
  product parametrization or clearance from all of the inward domain.
  This compatibility and construction are isolated by
  OAIWhitneyAnnularAdapter.

This was a strictly earlier producer than the DET conclusion: it contains
no locally flat disk, ambient filling homeomorphism, Whitney move or
final family. Unlike assuming flat interior disks, the OAI filling
and full framing transport are proved. We do not claim the stronger
coordinate-realization condition holds for every literal frozen OG/grope
record; future work may need richer geometry from P1A or a different
localization theorem. The sphere-free interface closes conditional on
exactly this stated residual. No unconditional fact is silently assumed.

DET imports both acceptance files. The first three residual arguments
were lane P1A's original 11:24 UTC residuals (see their REPORT). The
following continuation results describe the now smaller P1B residual.

## 6. Initial-session files and builds

New main modules:
- Core/TwoScaleProp16InterfaceV2_4D.lean
- Core/OAITowerWhitneyBridge4D.lean
- Core/OAIHeight2GropeReduction4D.lean
- Core/OAITowerChartObstructions4D.lean
- Accept/P1B.lean, Accept/DET.lean

Vendor edits only within OAIBridge:
- EuclideanCompat.lean (one derivative proof)
- LocalTowerDiskFilling.lean (subtype term corrections)
- PrescribedCollarTube.lean (new)
- CornerDomainObstruction.lean (new)

Other files: append coord_lead/W2/INTERFACE_NOTES.md; report, logs,
direct-build script under coord_lead/W2/P1B/; compiled main mixed objects
and read-only symlink overlay in Poincare4DModern/Accept/.direct/.
No edits of OAI/, frozen interfaces, root module, lakefile, manifest or
reference PDFs.

Successful commands (from project root):

    PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.TwoScaleProp16InterfaceV2_4D
    # 3178 jobs; interface-build.log
    (cd vendor/oai_smooth_sphere && PATH="$PWD/../../../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build OAIBridge.LocalTowerDiskFilling)
    # 3634 jobs; vendor-build.log
    (cd vendor/oai_smooth_sphere && PATH="$PWD/../../../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build OAIBridge.PrescribedCollarTube)
    # 3635 jobs; tube-build.log
    (cd vendor/oai_smooth_sphere && PATH="$PWD/../../../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build OAIBridge.CornerDomainObstruction)
    # 3324 jobs; corner-build.log
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAITowerWhitneyBridge4D.lean
    # bridge-build.log
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAIHeight2GropeReduction4D.lean
    # reduction-build.log
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAITowerChartObstructions4D.lean
    # obstruction-build.log
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/P1B.lean
    # accept-build.log
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/DET.lean
    # det-build.log

All direct commands completed successfully; no simultaneous builds in
this lane. The script is included below. Lean 4.35's prefix resolution
stops at the first matching package root, not the first matching object
file: direct output includes a read-only symlink overlay of existing
main library objects, permitting subsequent direct mixed modules to
import both it and direct-built modules. No main object overwritten.
LEAN_PATH is the overlay, main and vendor libraries and stable435
package library paths, then the specified toolchain lean -o ... -i ....

Proposed Lake change for lead after fleet idle: add the vendored library
as local package in main lakefile.toml (using existing shared stable435
mathlib; refresh manifest at that time):

    [[require]]
    name = "oai_smooth_sphere"
    path = "vendor/oai_smooth_sphere"

Do not do this during wave. After adoption verify single-target
lake build Poincare4DModern.Accept.P1B and
lake build Poincare4DModern.Accept.DET.

Frozen SHA-256 verified:

    b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498  Outer/BKKPR20_ActiveEndToEndBridge5D.lean
    20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533  Core/TwoScaleDETInterface4D.lean
    6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123  Core/TwoScaleProp16Interface4D.lean
    d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a  Final/MasterReduction.lean

## 7. Initial-session exact printed axiom audits

interface-build.log:
```text
info: Poincare4DModern/Core/TwoScaleProp16InterfaceV2_4D.lean:163:0: 'Poincare4DModern.Core.twoScaleGenuineSmoothCInfDETStatement_of_v2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/TwoScaleProp16InterfaceV2_4D.lean:164:0: 'Poincare4DModern.Core.flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

vendor-build.log:
```text
info: OAIBridge/NoncompactPasting.lean:249:0: 'Homeomorph.pasteLocallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:250:0: 'Homeomorph.pasteLocallyFinite_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:251:0: 'Homeomorph.pasteLocallyFinite_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:252:0: 'Homeomorph.pasteLocallyFinite_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:253:0: 'Homeomorph.pasteLocallyFinite_symm_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:254:0: 'Homeomorph.pasteLocallyFinite_image' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:255:0: 'Homeomorph.pasteLocallyFinite_control' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:256:0: 'Homeomorph.extendOfOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:201:0: 'OAIBridge.euclideanIso' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:202:0: 'OAIBridge.complexL2Iso' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:203:0: 'OAIBridge.complexIso' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:204:0: 'OAIBridge.complexIso_isDiffeomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:205:0: 'OAIBridge.complexIso_symm_isDiffeomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:206:0: 'OAIBridge.complexIso_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:207:0: 'OAIBridge.complexIso_symm_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:208:0: 'OAIBridge.no_maxNorm_linear_isometry_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:209:0: 'OAIBridge.diffeoOn_iff_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:210:0: 'OAIBridge.mfderiv_bijective_iff_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:211:0: 'OAIBridge.diffeoOn_iff_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:213:0: 'OAIBridge.RetractChartCompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:214:0: 'OAIBridge.diffeoOn_iff_contMDiffOn_manifold' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:223:0: 'OAIBridge.isOpen_tubeDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:224:0: 'OAIBridge.exists_uniform_disk_tube' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:225:0: 'OAIBridge.attachingBoundary_notMem_of_inward' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:226:0: 'OAIBridge.closedDisk_mapsTo_of_interior_and_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:227:0: 'OAIBridge.LocalTowerDisk.tube_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:228:0: 'OAIBridge.LocalTowerDisk.tube_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:229:0: 'OAIBridge.LocalTowerDisk.disk_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:230:0: 'OAIBridge.LocalTowerDisk.disk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:231:0: 'OAIBridge.LocalTowerDisk.framedParam_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:232:0: 'OAIBridge.LocalTowerDisk.framedDisk_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:233:0: 'OAIBridge.LocalTowerDisk.framedDisk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:234:0: 'OAIBridge.LocalTowerDisk.framedDisk_core' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:235:0: 'OAIBridge.LocalTowerDisk.tube_eq_attachingChart_near' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:236:0: 'OAIBridge.exists_local_flat_disk_of_openEmbedding_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:237:0: 'OAIBridge.exists_locallyFinite_disjoint_flat_disks_of_towers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

tube-build.log:
```text
info: OAIBridge/NoncompactPasting.lean:249:0: 'Homeomorph.pasteLocallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:250:0: 'Homeomorph.pasteLocallyFinite_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:251:0: 'Homeomorph.pasteLocallyFinite_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:252:0: 'Homeomorph.pasteLocallyFinite_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:253:0: 'Homeomorph.pasteLocallyFinite_symm_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:254:0: 'Homeomorph.pasteLocallyFinite_image' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:255:0: 'Homeomorph.pasteLocallyFinite_control' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/NoncompactPasting.lean:256:0: 'Homeomorph.extendOfOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:201:0: 'OAIBridge.euclideanIso' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:202:0: 'OAIBridge.complexL2Iso' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:203:0: 'OAIBridge.complexIso' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:204:0: 'OAIBridge.complexIso_isDiffeomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:205:0: 'OAIBridge.complexIso_symm_isDiffeomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:206:0: 'OAIBridge.complexIso_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:207:0: 'OAIBridge.complexIso_symm_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:208:0: 'OAIBridge.no_maxNorm_linear_isometry_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:209:0: 'OAIBridge.diffeoOn_iff_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:210:0: 'OAIBridge.mfderiv_bijective_iff_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:211:0: 'OAIBridge.diffeoOn_iff_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:213:0: 'OAIBridge.RetractChartCompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/EuclideanCompat.lean:214:0: 'OAIBridge.diffeoOn_iff_contMDiffOn_manifold' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:223:0: 'OAIBridge.isOpen_tubeDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:224:0: 'OAIBridge.exists_uniform_disk_tube' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:225:0: 'OAIBridge.attachingBoundary_notMem_of_inward' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:226:0: 'OAIBridge.closedDisk_mapsTo_of_interior_and_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:227:0: 'OAIBridge.LocalTowerDisk.tube_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:228:0: 'OAIBridge.LocalTowerDisk.tube_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:229:0: 'OAIBridge.LocalTowerDisk.disk_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:230:0: 'OAIBridge.LocalTowerDisk.disk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:231:0: 'OAIBridge.LocalTowerDisk.framedParam_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:232:0: 'OAIBridge.LocalTowerDisk.framedDisk_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:233:0: 'OAIBridge.LocalTowerDisk.framedDisk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:234:0: 'OAIBridge.LocalTowerDisk.framedDisk_core' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:235:0: 'OAIBridge.LocalTowerDisk.tube_eq_attachingChart_near' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:236:0: 'OAIBridge.exists_local_flat_disk_of_openEmbedding_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OAIBridge/LocalTowerDiskFilling.lean:237:0: 'OAIBridge.exists_locallyFinite_disjoint_flat_disks_of_towers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: OAIBridge/PrescribedCollarTube.lean:71:0: 'OAIBridge.exists_inward_framed_tube' depends on axioms: [propext, Classical.choice, Quot.sound]
```

corner-build.log:
```text
info: OAIBridge/CornerDomainObstruction.lean:39:0: 'OAIBridge.ambientTowerDomain_not_compact_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
```

bridge-build.log:
```text
'Poincare4DModern.Core.OAIInwardTowerChart.exists_ofCollaredTower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.OAIWhitneyTowerModel.exists_flat_framed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

reduction-build.log:
```text
'Poincare4DModern.Core.hP1B_v2_of_localTowerRealization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

obstruction-build.log:
```text
'Poincare4DModern.Core.outerWhitneySeam_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.no_open_inner_chart_through_old_seam' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.OAIInwardTowerChart.exists_ofAmbientTowerDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

accept-build.log:
```text
'Poincare4DModern.Accept.p1b_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

det-build.log:
```text
'Poincare4DModern.Accept.det_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## 8. Prior public declaration statements (still compiled)

### Poincare4DModern/Core/TwoScaleProp16InterfaceV2_4D.lean

```lean
theorem flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ₀ : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ₀ K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (W_int : ∀ k : OG.κ, FlatFramedDiskEmbedding (OG.b_W k))
      (_hWint_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)))
      (_hWint_small : ∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map))
      (_hWint_outer : ∀ k₁ k₂, Disjoint ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)
        (Set.range (W_int k₁).map))
      (_hWint_inner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (W_int k).map '' handleInterior),
      Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)

theorem twoScaleGenuineSmoothCInfDETStatement_of_v2
    (hA : hP1A_v2) (hB : hP1B_v2) :
    TwoScaleGenuineSmoothCInfDETStatement

def hP1A_v2 : Prop :=
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet)

def hP1B_v2 : Prop :=
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)

```

### vendor/oai_smooth_sphere/OAIBridge/PrescribedCollarTube.lean

```lean
theorem exists_inward_framed_tube
    {d : complexTwoSpace ≃ₜ complexTwoSpace} {g : FramedCircle}
    {U W : Set complexTwoSpace} (hu : IsOpen U) (hw : IsOpen W)
    (hc : MapsTo (diskMap d) ClosedD2 W)
    (hi : MapsTo (diskMap d) OpenD2 U) (hg : SameBoundaryGerm d g.chart)
    (hb : InwardBoundary g U) (ρmax : ℝ) (hmax : 0 < ρmax) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρmax ∧
      MapsTo d (closedNormalTube ρ) W ∧
      MapsTo d (inwardNormalTube ρ) U ∧
      ∀ p : complexTwoSpace, 1 - ρ ≤ ‖p.1‖ →
        ‖p.1‖ ≤ 1 + ρ → ‖p.2‖ ≤ ρ → d p = g.chart p

```

### vendor/oai_smooth_sphere/OAIBridge/CornerDomainObstruction.lean

```lean
theorem ambientTowerDomain_not_compact_collar {I : Type} [Finite I]
    {V : Set complexTwoSpace} {a : I → Collar V}
    (p : AmbientTowerDomain a) (i : I) : ¬ IsCompact (a i).support

```

### Poincare4DModern/Core/OAITowerWhitneyBridge4D.lean

```lean
lemma oaiThinParam_mem {ρ : ℝ} (hρ : 0 < ρ) (p : StandardHandle) :
    oaiThinParam ρ p ∈ OAIBridge.closedNormalTube ρ

lemma oaiThinHomeo_eq {ρ : ℝ} (hρ : 0 < ρ) (p : StandardHandle) :
    oaiThinHomeo ρ hρ (p.1.1, p.2.1) = oaiThinParam ρ p

lemma oaiThinParam_embedding {ρ : ℝ} (hρ : 0 < ρ) :
    IsEmbedding (oaiThinParam ρ)

lemma oaiThinParam_openInterior {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpen (oaiThinParam ρ '' handleInterior)

theorem exists_ofCollaredTower
    {V : Set M} {W : Set complexTwoSpace} (φ : V ≃ₜ W)
    (hv : IsOpen V) (hw : IsOpen W) (t : CollaredTower W)
    (hl : t.tower.HasLevels Tower.cappingPattern) :
    ∃ C : OAIInwardTowerChart M, C.V = V ∧ C.W = W ∧ C.tower = t.tower

lemma lift_isOpenEmbedding (C : OAIInwardTowerChart M) : IsOpenEmbedding C.lift

lemma thinMap_in_V (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W) (p : StandardHandle) :
    C.thinMap hρ d hd p ∈ C.V

lemma thinMap_isEmbedding (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W) :
    IsEmbedding (C.thinMap hρ d hd)

lemma thinMap_openInterior (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W) :
    IsOpen (C.thinMap hρ d hd '' handleInterior)

lemma thinMap_in_inward (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W)
    (hi : MapsTo d (OAIBridge.inwardNormalTube ρ) C.U)
    {p : StandardHandle} (hp : ‖(p.1 : Euc2)‖ < 1) :
    C.thinMap hρ d hd p ∈ C.inwardImage

lemma gluedCollar_outerInterior_sub
    {M : Type} [MetricSpace M] {K K' : Set M}
    {b' : FramedDiskBoundary M K'} {b : FramedDiskBoundary M K}
    (D : FlatFramedDiskEmbedding b') (C : OuterWhitneyCollar4D b' b)
    (hOuter : Disjoint (C.collarMap '' outerCollarOuterHalf) (range D.map))
    (hInner : C.collarMap '' outerCollarInnerOpen ⊆ D.map '' handleInterior) :
    C.collarMap '' oaiCollarOuterInterior ⊆
      (D.glueOuterCollar C hOuter hInner).map '' handleInterior

theorem OAIWhitneyTowerModel.exists_flat_framed
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {A oldInner : Set M} (T : OAIWhitneyTowerModel b A oldInner)
    (hAK : Disjoint A K) :
    ∃ F : FlatFramedDiskEmbedding b, range F.map ⊆ A ∧
      oldInner ⊆ F.map '' handleInterior

structure OAIInwardTowerChart (M : Type) [TopologicalSpace M] where
  V : Set M
  W : Set complexTwoSpace
  U : Set complexTwoSpace
  chart : V ≃ₜ W
  openV : IsOpen V
  openW : IsOpen W
  openU : IsOpen U
  U_sub : U ⊆ W
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels Tower.cappingPattern
  inward : InwardBoundary tower.attachingBoundary U
  interior_sub : tower.interiorSupport ⊆ U
  boundary_sub : MapsTo tower.attachingBoundary.chart attachingCircle W

structure OAIWhitneyAnnularAdapter {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (A oldInner : Set M)
    (C : OAIInwardTowerChart M) (ρ : ℝ) where
  narrowBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D narrowBoundary b
  collar_sub : range collar.collarMap ⊆ A
  clear : Disjoint (collar.collarMap '' outerCollarOuterHalf) C.inwardImage
  boundary_eq : ∀ p : attachingRegion,
    ∃ h : C.tower.attachingBoundary.chart (oaiThinParam ρ p.1) ∈ C.W,
      narrowBoundary.map p = C.lift ⟨_,h⟩
  inner_eq : ∀ y ∈ collar.collarMap '' outerCollarInnerOpen,
    ∃ q ∈ handleInterior, 1 - ρ ≤ ‖(q.1 : Euc2)‖ ∧
      ∃ h : C.tower.attachingBoundary.chart (oaiThinParam ρ q) ∈ C.W,
        y = C.lift ⟨_,h⟩
  old_inner_sub : oldInner ⊆ collar.collarMap '' oaiCollarOuterInterior

structure OAIWhitneyTowerModel {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (A oldInner : Set M) where
  C : OAIInwardTowerChart M
  chart_sub : C.V ⊆ A
  radius : ℝ
  radius_pos : 0 < radius
  adapters : ∀ ρ : ℝ, 0 < ρ → ρ ≤ radius →
    (∀ p : complexTwoSpace, 1 - ρ ≤ ‖p.1‖ → ‖p.1‖ ≤ 1 →
      ‖p.2‖ ≤ ρ → C.tower.attachingBoundary.chart p ∈ C.W) →
    Nonempty (OAIWhitneyAnnularAdapter b A oldInner C ρ)

```

### Poincare4DModern/Core/OAIHeight2GropeReduction4D.lean

```lean
lemma oaiSupport_avoids
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    {k : OG.κ} {A : Set M} (hsub : A ⊆ N₀ k ∪ OG.obstacleWExtᶜ) :
    Disjoint A OG.obstacleW ∧
      ∀ j, Disjoint ((OG.outerCollar j).collarMap '' outerCollarOuterHalf) A

theorem hP1B_v2_of_localTowerRealization
    (hTower : P1BLocalTowerRealization) : hP1B_v2

def P1BLocalTowerRealization : Prop :=
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            (∀ k, Nonempty (OAIWhitneyTowerModel (OG.b_W k) (A k)
              ((OG.outerCollar k).collarMap '' outerCollarInnerOpen)))

```

### Poincare4DModern/Core/OAITowerChartObstructions4D.lean

```lean
theorem outerWhitneySeam_mem_closure
    {M : Type} [MetricSpace M] {K K' : Set M}
    {b : FramedDiskBoundary M K'} {bfull : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b bfull) (p : attachingRegion) :
    b.map p ∈ closure (C.collarMap '' outerCollarOuterHalf)

theorem no_open_inner_chart_through_old_seam
    {M : Type} [MetricSpace M] {K K' V N : Set M}
    {b : FramedDiskBoundary M K'} {bfull : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b bfull) (hv : IsOpen V) (hVN : V ⊆ N)
    (hN : Disjoint N (C.collarMap '' outerCollarOuterHalf)) :
    Disjoint V (range b.map)

theorem OAIInwardTowerChart.exists_ofAmbientTowerDomain
    {M : Type} [TopologicalSpace M] {V : Set M} {W : Set complexTwoSpace}
    (φ : V ≃ₜ W) (hv : IsOpen V) (a : Unit → Collar W)
    (p : AmbientTowerDomain a) :
    ∃ C : OAIInwardTowerChart M, C.V = V ∧ C.W = W ∧
      SameBoundaryGerm C.tower.attachingBoundary.chart (a ()).boundary.chart

```

## 9. Exact direct-build script

```zsh
#!/bin/zsh
set -eu
cd "${0:A:h}/../../.."
# Lean resolves a package prefix at the first matching root. Mirror the
# existing main library with read-only symlinks; direct-built objects coexist
# there without modifying the main library or lakefile.
python3 - <<'PYOVERLAY'
from pathlib import Path
src = Path('.lake/build/lib/lean/Poincare4DModern').resolve()
dst = Path('Poincare4DModern/Accept/.direct/Poincare4DModern').resolve()
for p in src.rglob('*'):
    q = dst / p.relative_to(src)
    if p.is_dir():
        q.mkdir(parents=True, exist_ok=True)
    elif not q.exists() and not q.is_symlink():
        q.symlink_to(p)
PYOVERLAY
export LEAN_PATH="$PWD/Poincare4DModern/Accept/.direct:$PWD/.lake/build/lib/lean:$PWD/vendor/oai_smooth_sphere/.lake/build/lib/lean"
for d in "$PWD"/../stable435/formal/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$d"
done
f="$1"
out="Poincare4DModern/Accept/.direct/${f%.lean}"
mkdir -p "${out:h}"
"$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin/lean" -o "$out.olean" -i "$out.ilean" "$f"
```

## 10. Continuation 1 — new proved geometric subproblems

The new residual is a smaller actual producer, not merely a repackaging:
the caller supplies controlled upper-stage contracted SmoothCap4D
families, their cross-body clearance, local finiteness and relative
exterior inessentiality. The output asks for one fixed product collar
per OAI tower, not a family at every thin normal radius. All of the
additional supplied inputs and the transition from fixed collar to the
previous arbitrarily thin adapters have compiled proofs.

### A. Relative exterior π₁ geometry (11:35 UTC)
Core/OAIControlledInessential4D.lean:
- inessentialIn_of_controlled_filling turns an IsDeltaEtaOneConnected
  hypothesis into OAI relative InessentialIn V A for any δ-small A⊆V:
  every transport loop factors through the circle (OAI's
  exists_circle_factorization), its extension comes from the main
  controlled filling, and HasDiskExtension.trivialForAllTransports
  discharges the transport holonomy.
- outerWhitney_closedHalf_subset_outer_or_seam identifies the extra
  closed-half points as the attaching seam by scaling the radial
  coordinate by 2. grope_nhd_sdiff_seam_subset_exterior proves the exact
  exclusion using all off-diagonal collar hypotheses.
- height2Grope_hasInessentialNeighborhood_exterior uses
  interior(N₀ k)∩OG.obstacleWExtᶜ, which contains the full grope carrier
  minus its seam. This fulfills relative InessentialIn in the actual
  ambient exterior at the rebased δ_out scale. It is **not** intrinsic
  loop filling of a chart. All four printed standard axioms only.

### B. Actual controlled two-stage symmetric contraction (11:39 UTC)
Core/BKKPR17_18ControlledGropeContraction4D.lean:
- symmetricContractSurfaceStage_controlledAvoidance extracts the actual
  control and avoidance consequences of compiled symmetricContractSurfaceStage
  (using containment in the stage thickening, cap bands, and given open
  torus neighborhoods).
- SmoothModelHeight2Grope4D.contract_upperStages_controlled constructs
  actual regular smooth immersed framed caps for all stage1 basis circles.
  For each upper branch use the supplied interior N minus the root
  thickening as the torus-resolution domain; the upper branch's own
  thickening intersects the root exactly in its attaching region,
  and torusMap_disjoint_bdy excludes this region. The cap interiors avoid
  the entire body from the existing grope fields. This proves entire
  output range ⊆N, open-base fibers in interior N and disjoint from
  the full root thickening, with exact attached boundary.
- SmoothModelHeight2Grope4D.contract_to_smooth_cap_controlled then
  contracts the bottom stage as well. It gives an actual SmoothCap4D
  with regular full framing, range⊆N, open base fibers in interior N,
  agreeing with original stage1.baseMap on a collar r_col≤norm(u).
  Finiteness or transversality of the new immersion double points,
  pairwise separated caps, and geometric dual spheres are not claimed.

### C. Construct the variable-radius collars from a single product collar (11:46 UTC)
Core/OAIThinAnnularCoordinates4D.lean:
- oaiCollarRadius is the continuous strictly monotone piecewise affine
  radius change, slope 2ρ below the 1/2 seam, identity above it.
  It sends 1/4 to (1−ρ)/2. The explicit inverse is checked.
- oaiCollarNormal is thinNormalScale (ρ/R) (1/2), positive, equal to
  ρ/R on the inner half and equal to 1 on the far outer half ≥3/4.
- oaiCollarCompress_embedding proves the actual reparametrization on
  the closed annulus is an embedding. The constructed inverse coordinates
  identify the open interior image by strict inequalities in
  oaiCollarCompress_image_interior, and the open/subset/fixed/outer lemmas
  verify openness, containment and exact outer agreement.

Core/OAIFixedProductCollar4D.lean:
- OAIWhitneyFixedCollar: one OuterWhitneyCollar4D at an inward seam,
  common prescribed attaching chart parametrization in a fixed inner
  band, outward avoidance of C.inwardImage and the old inner collar in
  its far outer part. No family of adapters or filling homeomorphism.
- OAIWhitneyFixedCollar.exists_adapter proves the entire variable-radius
  family for arbitrarily thin ρ by composing with oaiCollarCompress.
  The compressed inner half lies in the germ band (1−ρ≤norm(u)<1,
  norm(v)<ρ), which gives the original inner_eq and boundary_eq. The
  fixed far part contains oldInner and the outer half remains disjoint
  from C.inwardImage. The narrowed boundary is the exact reparametrized
  full attaching solid torus, not a core-only circle.
- OAIWhitneyFixedCollar.toTowerModel compiles using radius
  min R (min (1/2) (1−2*t₀)) and the proved adapter for every ρ.
  A single fixed product collar is a genuinely earlier geometric
  hypothesis, though its existence is still unproved for arbitrary OG.

### D. Locally finite preparation avoiding other bodies (11:48 UTC)
Core/OAIControlledCapPreparation4D.lean:
- gropeNeighborhoods_locallyFinite obtains LocallyFinite N₀ from proper
  r, the radius bound on the given N₀, and an attaching seam anchor in
  OG.whitney_lf. The input never assumed local finiteness of N₀.
- isCompact_bodyCarrier_v2 and carrier_subset_body_union_caps_v2 prove
  the required body facts for height 2.
- exists_controlled_upperCaps_avoiding_otherBodies contracts simultaneously
  in N₀ k minus the closed union of all other bodies. The original
  hBody_pw/hCapBody_cross imply the given grope carrier is retained, the
  away-from-seam interior survives, and the contraction output therefore
  avoids all other bodies. This removes the cross-body part of
  separation, but not cap-cap separation.

### E. Smaller acceptance residual and rebuilt consumer (11:50 UTC)
Core/OAIPreparedTowerRealization4D.lean:
- P1BPreparedTowerRealization : Prop (full definition below).
- P1BLocalTowerRealization_of_prepared proves the previous residual
  from the new one, using the compiled A–D theorems to supply the
  actual upper caps, cross-body control, local finiteness, relative
  inessential neighborhood and the whole annular adapter family.
- hP1B_v2_of_preparedTowerRealization yields the same adopted hP1B_v2.
- Accept/P1B.lean now has only the smaller named residual
  P1BPreparedTowerRealization. Accept/DET.lean imports both revised
  acceptance files and has this residual plus the current P1A residuals.
  Both rebuilt, including re-targeting DET to the P1A prepared residual names
at 11:53 UTC; print exactly the three standard axioms. No changes
  to V2, frozen declarations, OAI sources, Lake/manifest, or other lanes.

Remaining mathematical work: cap-cap separation and ambient meridian
lifting / geometric dual construction; realize actual admissible
four-level OAI towers with chartable support in separated controlled
neighborhoods; produce the *fixed* inward product collar. The latter's
existence is not automatic from old hInner_GW, which is only a
set-containment condition. The new residual is a named sufficient
condition, not a claim that the original V2 implies it already.
The lead has now authorized V3 (see continuation 2 below).

### Continuation files and commands

New files under Core:
- OAIControlledInessential4D.lean
- BKKPR17_18ControlledGropeContraction4D.lean
- OAIThinAnnularCoordinates4D.lean
- OAIFixedProductCollar4D.lean
- OAIControlledCapPreparation4D.lean
- OAIPreparedTowerRealization4D.lean

Changed only Accept/P1B.lean and Accept/DET.lean in addition to report,
logs/direct build outputs and append-only INTERFACE_NOTES.md.
Build commands (sequential, one build at a time) from project root:

    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAIControlledInessential4D.lean
    PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR17_18ControlledGropeContraction4D
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAIThinAnnularCoordinates4D.lean
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAIFixedProductCollar4D.lean
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAIControlledCapPreparation4D.lean
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAIPreparedTowerRealization4D.lean
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/P1B.lean
    zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/DET.lean

All succeeded. The Lake contraction module build completed 3204 jobs.
Exact direct script in §9, unchanged. Frozen hashes rechecked at
11:50 UTC, all four identical to §6. Actual axiom audits below.

### Continuation 1 exact axiom outputs

inessential-build.log:
```text
'Poincare4DModern.Core.inessentialIn_of_controlled_filling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outerWhitney_closedHalf_subset_outer_or_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.grope_nhd_sdiff_seam_subset_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.height2Grope_hasInessentialNeighborhood_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

contraction-build.log:
```text
info: Poincare4DModern/Core/BKKPR17_18ControlledGropeContraction4D.lean:258:0: 'Poincare4DModern.Core.symmetricContractSurfaceStage_controlledAvoidance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR17_18ControlledGropeContraction4D.lean:259:0: 'Poincare4DModern.Core.SmoothModelHeight2Grope4D.contract_upperStages_controlled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR17_18ControlledGropeContraction4D.lean:261:0: 'Poincare4DModern.Core.SmoothModelHeight2Grope4D.contract_to_smooth_cap_controlled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

annular-coordinates-build.log:
```text
'Poincare4DModern.Core.oaiCollarCompress_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.oaiCollarCompress_image_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
```

fixed-collar-build.log:
```text
'Poincare4DModern.Core.OAIWhitneyFixedCollar.exists_adapter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.OAIWhitneyFixedCollar.toTowerModel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

cap-preparation-build.log:
```text
'Poincare4DModern.Core.gropeNeighborhoods_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.exists_controlled_upperCaps_avoiding_otherBodies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

prepared-reduction-build.log:
```text
'Poincare4DModern.Core.P1BLocalTowerRealization_of_prepared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.hP1B_v2_of_preparedTowerRealization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

accept-continuation1-build.log:
```text
'Poincare4DModern.Accept.p1b_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

det-continuation1-build.log:
```text
'Poincare4DModern.Accept.det_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### Current acceptance signatures and full new declarations

Poincare4DModern/Accept/P1B.lean
```lean
theorem Poincare4DModern.Accept.p1b_closed
    (hTower : Poincare4DModern.Core.P1BPreparedTowerRealization) :
    Poincare4DModern.Core.hP1B_v2

```

Poincare4DModern/Accept/DET.lean
```lean
theorem Poincare4DModern.Accept.det_closed
    (hCasson : Poincare4DModern.Core.P1ACassonIterationHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_prepared)
    (hTubing : Poincare4DModern.Core.P1AStage4TubingAttachments_prepared)
    (hTower : Poincare4DModern.Core.P1BPreparedTowerRealization) :
    Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETStatement

```

Poincare4DModern/Core/OAIPreparedTowerRealization4D.lean
```lean
theorem P1BLocalTowerRealization_of_prepared
    (h : P1BPreparedTowerRealization) : P1BLocalTowerRealization

theorem hP1B_v2_of_preparedTowerRealization
    (h : P1BPreparedTowerRealization) : hP1B_v2

def P1BPreparedTowerRealization : Prop :=
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
          (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
          (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
          (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
          (_hCA_disj : ∀ k j, Disjoint
            ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCB_disj : ∀ k j, Disjoint
            ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hNlf : LocallyFinite N₀)
          (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
            ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map)),
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            ∃ C : OG.κ → OAIInwardTowerChart M,
              (∀ k, (C k).V ⊆ A k) ∧
              (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
                ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)))

```

Poincare4DModern/Core/OAIControlledInessential4D.lean
```lean
theorem inessentialIn_of_controlled_filling
    {M : Type} [TopologicalSpace M] {r : M → HalfLine}
    {V A : Set M} {δ η : ControlRadius}
    (hfill : IsDeltaEtaOneConnected (fun x : V => r x.1) δ η)
    (hAV : A ⊆ V) (hsmall : HasControlDiameter r δ A) :
    InessentialIn V A

theorem outerWhitney_closedHalf_subset_outer_or_seam
    {M : Type} [MetricSpace M] {K K' : Set M}
    {b : FramedDiskBoundary M K'} {bf : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b bf) :
    C.collarMap '' outerCollarClosedHalf ⊆
      C.collarMap '' outerCollarOuterHalf ∪ range b.map

theorem grope_nhd_sdiff_seam_subset_exterior
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) :
    N₀ k \ range (OG.b_W k).map ⊆ OG.obstacleWExtᶜ

theorem height2Grope_hasInessentialNeighborhood_exterior
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (G_W : ∀ k, SmoothModelHeight2Grope4D (OG.b_W k))
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) :
    HasInessentialNeighborhood OG.obstacleWExtᶜ
      ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map)

```

Poincare4DModern/Core/BKKPR17_18ControlledGropeContraction4D.lean
```lean
theorem symmetricContractSurfaceStage_controlledAvoidance
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (CA : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (CB : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCA : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {V N Z : Set M} (hVo : IsOpen V) (hVN : V ⊆ N) (hVK : Disjoint V K)
    (hVZ : Disjoint V Z)
    (hVtor : ∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆ V)
    (hS : S.toThickened.thickening ⊆ N)
    (hCA_N : ∀ j, range (CA j).disc.framing ⊆ N)
    (hCB_N : ∀ j, range (CB j).disc.framing ⊆ N)
    (hSZ : Disjoint (S.toThickened.thickening \ range b.map) Z)
    (hCA_Z : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z)
    (hCB_Z : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      range C.disc.framing ⊆ N ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z

theorem SmoothModelHeight2Grope4D.contract_upperStages_controlled
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {N : Set M}
    (hGN : G.toEmbeddedCappedGrope4D.carrier ⊆ N)
    (hGint : G.toEmbeddedCappedGrope4D.carrier \ range b.map ⊆ interior N)
    (hNK : Disjoint N K) :
    ∃ (CA : ∀ j : Fin G.stage1.toThickened.genus, SmoothCap4D (G.stage1.toThickened.basisA j))
      (CB : ∀ j : Fin G.stage1.toThickened.genus, SmoothCap4D (G.stage1.toThickened.basisB j)),
      (∀ j, range (CA j).disc.framing ⊆ N) ∧
      (∀ j, range (CB j).disc.framing ⊆ N) ∧
      (∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.stage1.toThickened.thickening) ∧
      (∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.stage1.toThickened.thickening) ∧
      (∀ j, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior N) ∧
      (∀ j, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior N)

theorem SmoothModelHeight2Grope4D.contract_to_smooth_cap_controlled
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {N : Set M}
    (hGN : G.toEmbeddedCappedGrope4D.carrier ⊆ N)
    (hGint : G.toEmbeddedCappedGrope4D.carrier \ range b.map ⊆ interior N)
    (hNK : Disjoint N K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ), r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = G.stage1.baseMap (handleToEuc4 p)) ∧
      range C.disc.framing ⊆ N ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior N

```

Poincare4DModern/Core/OAIThinAnnularCoordinates4D.lean
```lean
lemma oaiCollarRadius_leHalf {ρ t : ℝ} (ht : t ≤ 1/2) :
    oaiCollarRadius ρ t = 1/2 + (2 * ρ) * (t - 1/2)

lemma oaiCollarRadius_geHalf {ρ t : ℝ} (ht : 1/2 ≤ t) :
    oaiCollarRadius ρ t = t

lemma oaiCollarRadiusInv_leHalf {ρ t : ℝ} (ht : t ≤ 1/2) :
    oaiCollarRadiusInv ρ t = 1/2 + (2 * ρ)⁻¹ * (t - 1/2)

lemma oaiCollarRadiusInv_geHalf {ρ t : ℝ} (ht : 1/2 ≤ t) :
    oaiCollarRadiusInv ρ t = t

lemma oaiCollarRadius_leftInverse {ρ : ℝ} (hρ : 0 < ρ) :
    LeftInverse (oaiCollarRadiusInv ρ) (oaiCollarRadius ρ)

lemma oaiCollarRadius_rightInverse {ρ : ℝ} (hρ : 0 < ρ) :
    RightInverse (oaiCollarRadiusInv ρ) (oaiCollarRadius ρ)

lemma oaiCollarRadius_strictMono {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMono (oaiCollarRadius ρ)

lemma oaiCollarRadius_quarter (ρ : ℝ) : oaiCollarRadius ρ (1/4) = (1-ρ)/2

lemma oaiCollarRadius_half (ρ : ℝ) : oaiCollarRadius ρ (1/2) = 1/2

lemma oaiCollarRadius_one (ρ : ℝ) : oaiCollarRadius ρ 1 = 1

lemma continuous_oaiCollarRadius (ρ : ℝ) : Continuous (oaiCollarRadius ρ)

lemma continuous_oaiCollarRadiusInv (ρ : ℝ) : Continuous (oaiCollarRadiusInv ρ)

lemma oaiCollarNormal_bounds {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R)
    (t : ℝ) : 0 < oaiCollarNormal ρ R t ∧ oaiCollarNormal ρ R t ≤ 1

lemma oaiCollarNormal_leHalf {ρ R t : ℝ} (ht : t ≤ 1/2) :
    oaiCollarNormal ρ R t = ρ/R

lemma oaiCollarNormal_geThreeQuarter {ρ R t : ℝ} (ht : 3/4 ≤ t) :
    oaiCollarNormal ρ R t = 1

lemma continuous_oaiCollarNormal (ρ R : ℝ) : Continuous (oaiCollarNormal ρ R)

lemma oaiCollarCompress_norm {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) (p : outerCollarAnnulus) :
    ‖((oaiCollarCompress ρ R hρ hρhalf hR hρR p).1.1 : Euc2)‖ =
      oaiCollarRadius ρ ‖(p.1.1 : Euc2)‖

lemma oaiCollarCompress_normalNorm {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) (p : outerCollarAnnulus) :
    ‖((oaiCollarCompress ρ R hρ hρhalf hR hρR p).1.2 : Euc2)‖ =
      oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ * ‖(p.1.2 : Euc2)‖

lemma oaiCollarCompress_embedding {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    IsEmbedding (oaiCollarCompress ρ R hρ hρhalf hR hρR)

theorem oaiCollarCompress_image_interior {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    oaiCollarCompress ρ R hρ hρhalf hR hρR '' oaiCollarInterior =
      {q : outerCollarAnnulus |
        1/4 < oaiCollarRadiusInv ρ ‖(q.1.1 : Euc2)‖ ∧
        oaiCollarRadiusInv ρ ‖(q.1.1 : Euc2)‖ < 1 ∧
        ‖(q.1.2 : Euc2)‖ < oaiCollarNormal ρ R (oaiCollarRadiusInv ρ ‖(q.1.1 : Euc2)‖)}

lemma oaiCollarCompress_image_interior_open {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    IsOpen (oaiCollarCompress ρ R hρ hρhalf hR hρR '' oaiCollarInterior)

lemma oaiCollarCompress_interior_subset {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    oaiCollarCompress ρ R hρ hρhalf hR hρR '' oaiCollarInterior ⊆ oaiCollarInterior

lemma oaiCollarCompress_fixed_far {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) (p : outerCollarAnnulus)
    (hp : (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖) :
    oaiCollarCompress ρ R hρ hρhalf hR hρR p = p

lemma oaiCollarCompress_outer {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    MapsTo (oaiCollarCompress ρ R hρ hρhalf hR hρR) outerCollarOuterHalf outerCollarOuterHalf

```

Poincare4DModern/Core/OAIFixedProductCollar4D.lean
```lean
lemma oaiSeamPoint_norm (p : attachingRegion) :
    ‖((oaiSeamPoint p).1.1 : Euc2)‖ = 1/2

lemma oaiSeamPoint_embedding : IsEmbedding oaiSeamPoint

theorem OAIWhitneyFixedCollar.exists_adapter
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {A oldInner : Set M} {C : OAIInwardTowerChart M}
    (F : OAIWhitneyFixedCollar b A oldInner C) {ρ : ℝ}
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2) (hρR : ρ ≤ F.R) (hρt : ρ ≤ 1 - 2*F.t₀) :
    Nonempty (OAIWhitneyAnnularAdapter b A oldInner C ρ)

structure OAIWhitneyFixedCollar {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (A oldInner : Set M)
    (C : OAIInwardTowerChart M) where
  innerBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D innerBoundary b
  collar_sub : range collar.collarMap ⊆ A
  clear : Disjoint (collar.collarMap '' outerCollarOuterHalf) C.inwardImage
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1/2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ →
    ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    ∃ h : C.tower.attachingBoundary.chart
      ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1) ∈ C.W,
      collar.collarMap p = C.lift ⟨_,h⟩
  old_inner_far : oldInner ⊆ collar.collarMap '' {p : outerCollarAnnulus |
    (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}

```

Poincare4DModern/Core/OAIControlledCapPreparation4D.lean
```lean
theorem gropeNeighborhoods_locallyFinite
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (G_W : ∀ k, SmoothModelHeight2Grope4D (OG.b_W k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) :
    LocallyFinite N₀

lemma SmoothModelHeight2Grope4D.isCompact_bodyCarrier_v2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    IsCompact G.toEmbeddedCappedGrope4D.bodyCarrier

lemma SmoothModelHeight2Grope4D.carrier_subset_body_union_caps_v2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    G.toEmbeddedCappedGrope4D.carrier ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier ∪ G.toEmbeddedCappedGrope4D.capsCarrier

theorem exists_controlled_upperCaps_avoiding_otherBodies
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (G_W : ∀ k, SmoothModelHeight2Grope4D (OG.b_W k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) :
    ∃ (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
      (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisB j)),
      (∀ k j, range (CA k j).disc.framing ⊆ N₀ k) ∧
      (∀ k j, range (CB k j).disc.framing ⊆ N₀ k) ∧
      (∀ k j, Disjoint ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening) ∧
      (∀ k j, Disjoint ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening) ∧
      (∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)

```

# Additional compiled geometry after the third V3 reduction (14:41 UTC)

These are real new Lean results, separate from the downstream charts.
They do not claim first-layer body-relative separation or balance.

| File (Core/) | Build log | Actual conclusion |
|---|---|---|
| OAIV3RegularLatitudeProducer4D | v3-regular-latitude-producer-build.log | regular framed complementary latitude cap in V3's actual geometric sphere, all stated old clearance |
| OAIRootBaseGuideDisc4D | root-guide-sign-build.log | actual strict-base guide handle through arbitrary two clear points, exact full framing and regularity, exact oriented transverse sign transport |
| BKKPR17_18CoreFixedNormalThinning4D | v3-core-fixed-thin-build.log | strict thinning of open-base normal fibers into old handleInterior, exact global zero-sheet and boundary |
| BKKPR17_18TripleFreeCaps4D | v3-triplefree-caps-build.log | finite generic self/mutual transverse and triple-free disc family relative full attachments |
| OAIV3TripleFreeCaps4D | v3-triple-free-caps-build.log | actual selected V3 triple-free cap packet; all old body/dual/control retained |
| OAIV3RootTube4D | v3-root-tube-retention-build.log | actual one-root-crossing tube into Q.dual, root core set loses exactly selected hit, new core off all higher thickenings; strict parameter germ retention at each remaining hit |
| OAIV3StrictRootTube4D | v3-strict-root-tube-build.log | supplies actual guide, thins to regular SmoothCap with exact boundary, all remaining crossing germs unchanged |
| OAIV3IteratedRootTubes4D | v3-iterated-root-tubes-build.log | removes **all** finite simple transverse strict-base root hits, no new higher contact, original cap/root/dual control |
| OAIV3ParallelDualShift4D | v3-parallel-dual-shift-build.log | full new actual V3 handoff Q' with normal-parallel smaller dual, product patch preserved, avoids all finite forbidden root centers / all finite moving-cap root hits |
| BKKPR17_18CapExitParent4D | cap-exit-parent-build.log | regular cap's actual outward extension at any seam point enters its native parent thickening (radial direction), exact coorientation |
| BKKPR17_18CapToParentCore4D | cap-to-parent-core-build.log | actual regular enlarged cap with boundary on parent's zero torus via full native annular transport, proper outside original parent core, controlled relative glue; deep core retained |
| BKKPR17_18WholeCapThinning4D | whole-cap-thinning-build.log | uniform geometric cap thinning into arbitrary open room containing its compact core + entire attaching region, then LF family separated full frames |
| OAIV3BalancedCapSeparation4D | v3-balanced-cap-separation-build.log | actual separation-to-thickening theorem preserving sign sum and all controls; exact named first residual |
| OAISeparatedGeometricTowerAssemblyV3_4D | v3-separated-assembly-build.log | consumer of two strictly narrower residuals; uses actual triple-free and normal-thickening theorems |
| BKKPR17_18RelativeGenericCap4D | relative-generic-cap-build.log | actual moving cap in general position against finite fixed guide handles with simple crossing preimages and finite protected point clearance |
| BKKPR17_18LocalGuideCoverage4D | local-guide-coverage-build.log | finite actual framed guide handles covering all initially isolated sheet crossings from actual local charts, full boundary/normal separation |
| BKKPR17_18RelativeCapArcPushDown4D | relative-cap-arc-push-build.log | actual relative push-down arc avoids finitely many forbidden target parameters (target itself need NOT avoid all protected sets) |
| BKKPR17_18RelativeIteratedCapPushDown4D | relative-iterated-cap-push-build.log | all chosen simple core crossings removed, every protected subset intersection retained exactly |
| BKKPR17_18PushDownAcrossCaps4D | push-down-across-caps-build.log | one moving cap off every member of finite fixed cap family; exact preservation of other targets during each move, protected Z, control, composed smooth diffeo |
| BKKPR17_18FiniteCoreCapSeparation4D | finite-core-cap-separation-build.log | finite entire family, pairwise disjoint cap cores, exact pointwise frame and core transport by individual relative smooth ambient diffeomorphisms, all own attaching regions fixed |
| OAIV3LocalCoreCapSeparation4D | v3-local-core-cap-separation-build.log | actual V3 theorem at each k: top caps have pairwise disjoint cores, every framing in interior N₀ k, completely clear of entire root thickening, geometric duals, foreign bodies and closed exterior obstacle; exact self-pair parameter coincidences retained. **Only own upper stage bodies may acquire intersections.** |

All listed final builds have only the three standard axioms. Some
harmless linter warnings in older modules, no error in final logs.
The direct command for each Core file is literally
`zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/<file>.lean`;
for Accept/P1B and DET it is the same script on the corresponding file.
The script and actual LEAN_PATH are given in earlier report.
All source additions are in lane scope; no OAI vendored source changed.

## Current hardest gap and next attack

The local core separation uses actual moves of the *moving* cap, with
all other cores protected except the chosen target. It is not the
BKKPR cap separation theorem: sliding a crossing past a top cap's
boundary may enter an upper body and can create attaching-range
contacts. Nor does an ambient diffeomorphism turn an initially
unbalanced cap into a balanced one. Thus the first residual remains.

For true height raising/17.7: route these contacts down each upper
surface along its native chart; the complementary root child gives a
punctured transverse grope by the compiled Fig.17.2 factory. Contract
two parallel copies or tube into the capped surface before contracting.
The same native linking-annulus construction on a contracted opposite
cap gives a geometric dual sphere. Its global smooth extension is NOT
automatic for an arbitrary sphere built by gluing discs: the global
`CInfFramedSphere.extMap` would force nullhomotopy. We are constructing
an explicit null filling of the doubled cap/link annulus (the annular
normal winding contracts through the native normal disk) and a
relative smooth extension preserving the sphere germ. The actual
glue and cross-body clearance then must be proved. For balanced
self-intersections use symmetric contractions with two opposite
orientation parallel copies, exact signed pairing across every old
crossing and local arch contributions. Full frozen cap attachment
normal framing is not the OAI self-plumbing boundary framing for a
nonbalanced immersed cap (A8 general theorem rotates by its twist);
we have **not** assumed away that issue. If exact retention of the
old top seam frame proves stronger than the mathematical operation,
repair the first-layer residual while retaining exact adopted DET
boundary and compiled consumer.

Other residual: decision 15 selected-root-torus common-chart
GO/NO-GO acknowledged. The compiled internal transverse-copy factory
is for an opposite upper child, not a root transverse torus; V3 Q.dual
is already a regular immersed sphere. Decision 16 reassigns stopped
A9 body stage to FAB2 (also assembly), A8 follow-on selected (G,V) to
P1C (also second-layer geometry), no duplicate work by P1B. The
compiled P1C prepared consumer does not itself produce its geometric
root supports. The prior control fills and proper meridians are in
ambient M and require such actual selected geometry. No arbitrary
small ambient set is claimed to lie in a Euclidean chart.

## Full statements of new key proved results and residuals

### OAIV3RootTube4D.lean

```lean
theorem P1BGeometricHandoffV3.exists_tube_rootCoreCrossing_withRetention
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_F b_D : FramedDiskBoundary M OG.obstacleW}
    (F : SmoothCap4D b_F) (D : SmoothCap4D b_D)
    (f : Euc2 → Euc2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hf : ∀ u ∈ ClosedD2, f u ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hFmap : ∀ p : StandardHandle, F.disc.framing p =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (f p.1.1,ν • p.2.1)))
    (hF_inj : Injective F.disc.framing)
    {a c y : Euc2} (ha : a ∈ OpenD2) (hc : c ∈ OpenD2) (hy : y ∈ OpenD2)
    (hac : a ≠ c) (hHit : f c = Q.hitBase k)
    (hDF : discCoreMap4D D.disc y = discCoreMap4D F.disc a)
    (hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D F.disc) y a ≠ 0)
    (hFg_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F.disc)
      (sphereLocalCoreMap4D (Q.dual k) (Q.hitSphere k)) c (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0)
    (hEnd : discCoreMap4D F.disc c ∉ range D.disc.core)
    (hSingle : ∀ x : ClosedD2, D.disc.core x = discCoreMap4D D.disc y → x.1 = y)
    (hGuideFin : {u : ClosedD2 | F.disc.core u ∈ range D.disc.core}.Finite)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite) :
    ∃ D' : CInfFramedDisc b_D,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      range D'.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      range D'.core ∩ (G_W k).stage1.toThickened.coreSurface =
        (range D.disc.core ∩ (G_W k).stage1.toThickened.coreSurface) \ {discCoreMap4D D.disc y} ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) ∧
      D'.framing '' handleInterior ⊆ D.disc.framing '' handleInterior ∪
        (G_W k).stage1.toThickened.thickening ∪ range (Q.dual k).framing ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
        (∀ u : ClosedD2, ρ₀ ≤ ‖u.1-y‖ → D'.core u = D.disc.core u) ∧
        (∀ u : ClosedD2, ‖u.1-y‖ < ρ₀ →
          D'.core u ∉ (G_W k).stage1.toThickened.coreSurface) ∧
        (∀ u : ClosedD2, D'.core u ∈ (G_W k).stage1.toThickened.coreSurface → ρ₀ < ‖u.1-y‖)

theorem P1BGeometricHandoffV3.exists_tube_rootCoreCrossing
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_F b_D : FramedDiskBoundary M OG.obstacleW}
    (F : SmoothCap4D b_F) (D : SmoothCap4D b_D)
    (f : Euc2 → Euc2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hf : ∀ u ∈ ClosedD2, f u ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hFmap : ∀ p : StandardHandle, F.disc.framing p =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (f p.1.1,ν • p.2.1)))
    (hF_inj : Injective F.disc.framing)
    {a c y : Euc2} (ha : a ∈ OpenD2) (hc : c ∈ OpenD2) (hy : y ∈ OpenD2)
    (hac : a ≠ c) (hHit : f c = Q.hitBase k)
    (hDF : discCoreMap4D D.disc y = discCoreMap4D F.disc a)
    (hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D F.disc) y a ≠ 0)
    (hFg_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F.disc)
      (sphereLocalCoreMap4D (Q.dual k) (Q.hitSphere k)) c (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0)
    (hEnd : discCoreMap4D F.disc c ∉ range D.disc.core)
    (hSingle : ∀ x : ClosedD2, D.disc.core x = discCoreMap4D D.disc y → x.1 = y)
    (hGuideFin : {u : ClosedD2 | F.disc.core u ∈ range D.disc.core}.Finite)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite) :
    ∃ D' : CInfFramedDisc b_D,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      range D'.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      range D'.core ∩ (G_W k).stage1.toThickened.coreSurface =
        (range D.disc.core ∩ (G_W k).stage1.toThickened.coreSurface) \ {discCoreMap4D D.disc y} ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core)
```

### OAIV3StrictRootTube4D.lean

```lean
theorem P1BGeometricHandoffV3.exists_tube_strictBaseCrossing
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_D : FramedDiskBoundary M OG.obstacleW}
    (D : SmoothCap4D b_D) {y p : Euc2} (hy : y ∈ OpenD2)
    (hp : p ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hCross : discCoreMap4D D.disc y = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p,0)))
    (hTr : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc)
      (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u,0))) y p ≠ 0)
    (hEnd : (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k,0)) ∉ range D.disc.core)
    (hSingle : ∀ x : ClosedD2, D.disc.core x = discCoreMap4D D.disc y → x.1 = y)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite)
    (hBroot : Disjoint (range b_D.map) (G_W k).stage1.toThickened.thickening)
    (hBdual : Disjoint (range b_D.map) (range (Q.dual k).framing)) :
    ∃ D' : SmoothCap4D b_D,
      range D'.disc.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      range D'.disc.core ∩ (G_W k).stage1.toThickened.coreSurface =
        (range D.disc.core ∩ (G_W k).stage1.toThickened.coreSurface) \ {discCoreMap4D D.disc y} ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ u : ClosedD2, D'.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface →
        D'.disc.core u = D.disc.core u ∧
        (u.1 ∈ OpenD2 → discCoreMap4D D'.disc =ᶠ[𝓝 u.1] discCoreMap4D D.disc))
```

### OAIV3IteratedRootTubes4D.lean

```lean
theorem P1BGeometricHandoffV3.exists_remove_allStrictBaseCrossings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_D : FramedDiskBoundary M OG.obstacleW}
    (D : SmoothCap4D b_D)
    (hHits : ∀ u : ClosedD2, D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface →
      u.1 ∈ OpenD2 ∧ ∃ p ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus,
        discCoreMap4D D.disc u.1 = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p,0)) ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D D.disc)
          (fun t : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (t,0))) u.1 p ≠ 0)
    (hEnd : (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k,0)) ∉ range D.disc.core)
    (hSingle : ∀ u : ClosedD2, D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface →
      ∀ v : ClosedD2, D.disc.core v = D.disc.core u → v = u)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite)
    (hBroot : Disjoint (range b_D.map) (G_W k).stage1.toThickened.thickening)
    (hBdual : Disjoint (range b_D.map) (range (Q.dual k).framing)) :
    ∃ D' : SmoothCap4D b_D,
      range D'.disc.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      Disjoint (range D'.disc.core) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core)
```

### OAIRootBaseGuideDisc4D.lean

```lean
theorem exists_rootBaseGuideDiffeo {g : ℕ} (hg : 1 ≤ g) {p q : Euc2}
    (hp : p ∈ strictRootPuncturedBase g) (hq : q ∈ strictRootPuncturedBase g)
    (hpq : p ≠ q) {Z : Set Euc2} (hZ : Z.Finite) (hpZ : p ∉ Z) (hqZ : q ∉ Z) :
    ∃ (ψ : SmoothEucDiffeo 2) (a b : Euc2),
      a ∈ OpenD2 ∧ b ∈ OpenD2 ∧ a ≠ b ∧ ψ.toEquiv a = p ∧ ψ.toEquiv b = q ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 → ψ.toEquiv u ∈ strictRootPuncturedBase g ∧ ψ.toEquiv u ∉ Z)

theorem SmoothModelHeight2Grope4D.exists_framedGuideDisc_of_diffeo
    (G : SmoothModelHeight2Grope4D b) (ψ : SmoothEucDiffeo 2)
    (hψ : ∀ u : Euc2, ‖u‖ ≤ 1 → ψ.toEquiv u ∈ strictRootPuncturedBase G.stage1.toThickened.genus) :
    ∃ (bF : FramedDiskBoundary M K) (F : CInfFramedDisc bF),
      (∀ x : StandardHandle, F.extMap (handleToEuc4 x) =
        G.stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv x.1.1,(1/2:ℝ) • x.2.1))) ∧
      Function.Injective F.framing ∧
      (∀ x : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 x)) ∘ F.extMap) (handleToEuc4 x))) ∧
      range F.framing ⊆ G.stage1.toThickened.intSet ∧
      (∀ j, Disjoint (range F.framing) (G.stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range F.framing) (G.stage2B j).toThickened.thickening)

theorem SmoothModelHeight2Grope4D.exists_rootBaseGuideDisc
    (G : SmoothModelHeight2Grope4D b) {p q : Euc2}
    (hp : p ∈ strictRootPuncturedBase G.stage1.toThickened.genus)
    (hq : q ∈ strictRootPuncturedBase G.stage1.toThickened.genus)
    (hpq : p ≠ q) {Z : Set Euc2} (hZ : Z.Finite) (hpZ : p ∉ Z) (hqZ : q ∉ Z) :
    ∃ (bF : FramedDiskBoundary M K) (F : CInfFramedDisc bF) (ψ : SmoothEucDiffeo 2) (x₀ x₁ : Euc2),
      x₀ ∈ OpenD2 ∧ x₁ ∈ OpenD2 ∧ x₀ ≠ x₁ ∧
      ψ.toEquiv x₀ = p ∧ ψ.toEquiv x₁ = q ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 → ψ.toEquiv u ∈ strictRootPuncturedBase G.stage1.toThickened.genus ∧ ψ.toEquiv u ∉ Z) ∧
      (∀ x : StandardHandle, F.extMap (handleToEuc4 x) =
        G.stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv x.1.1,(1/2:ℝ) • x.2.1))) ∧
      discCoreMap4D F x₀ = G.stage1.baseMap (euc2ProdToEuc4 (p,0)) ∧
      discCoreMap4D F x₁ = G.stage1.baseMap (euc2ProdToEuc4 (q,0)) ∧
      Function.Injective F.framing ∧
      (∀ x : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 x)) ∘ F.extMap) (handleToEuc4 x))) ∧
      range F.framing ⊆ G.stage1.toThickened.intSet ∧
      (∀ j, Disjoint (range F.framing) (G.stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range F.framing) (G.stage2B j).toThickened.thickening)

theorem SmoothModelSurfaceStage4D.guideDisc_core_germ
    (S : SmoothModelSurfaceStage4D b) (ψ : SmoothEucDiffeo 2)
    (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    {x : Euc2} (hx : x ∈ OpenD2) :
    discCoreMap4D F =ᶠ[𝓝 x] (fun u => S.baseMap (euc2ProdToEuc4 (ψ.toEquiv u,0)))

theorem SmoothModelSurfaceStage4D.guideDisc_sign_change_left
    (S : SmoothModelSurfaceStage4D b) (ψ : SmoothEucDiffeo 2)
    (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    (orient : SmoothOrientation4D M) (β : Euc2 → M)
    {x y : Euc2} (hx : x ∈ OpenD2)
    (hxclear : ψ.toEquiv x ∈ strictRootPuncturedBase S.toThickened.genus) :
    manifoldTransverseSign4D orient (discCoreMap4D F) β x y =
      (if 0 < LinearMap.det (fderiv ℝ ψ.toEquiv x).toLinearMap then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient (fun u => S.baseMap (euc2ProdToEuc4 (u,0))) β (ψ.toEquiv x) y

theorem SmoothModelSurfaceStage4D.guideDisc_sign_change_right
    (S : SmoothModelSurfaceStage4D b) (ψ : SmoothEucDiffeo 2)
    (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    (orient : SmoothOrientation4D M) (β : Euc2 → M)
    {x y : Euc2} (hx : x ∈ OpenD2)
    (hxclear : ψ.toEquiv x ∈ strictRootPuncturedBase S.toThickened.genus)
    (hEq : S.baseMap (euc2ProdToEuc4 (ψ.toEquiv x,0)) = β y) :
    manifoldTransverseSign4D orient β (discCoreMap4D F) y x =
      (if 0 < LinearMap.det (fderiv ℝ ψ.toEquiv x).toLinearMap then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient β (fun u => S.baseMap (euc2ProdToEuc4 (u,0))) y (ψ.toEquiv x)

theorem P1BGeometricHandoffV3.guideDisc_hit_sign
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    (ψ : SmoothEucDiffeo 2) (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    {x : Euc2} (hx : x ∈ OpenD2) (hHit : ψ.toEquiv x = Q.hitBase k) :
    manifoldTransverseSign4D P.orient (discCoreMap4D F)
      (sphereLocalCoreMap4D (Q.dual k) (Q.hitSphere k)) x (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0
```

### OAIV3ParallelDualShift4D.lean

```lean
theorem SmoothModelSurfaceStage4D.transverse_of_exactSphereNormalFiber
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K K' : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (g : CInfFramedSphere M K') (s : SphereS2)
    (c : Euc2) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x,v)) ∘ sphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (hFiber : ∀ w : ClosedD2, g.framing (s,w) = S.baseMap (euc2ProdToEuc4 (c+ρ•w.1,0))) :
    IsManifoldTransverseAt 4
      (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u,0)))
      (sphereLocalCoreMap4D g s) c (sphereLocalCoord4D s)

theorem exists_smallParallelRootShift (c : Euc2) {R : ℝ} (hR : 0 < R)
    {Z : Set Euc2} (hZ : Z.Finite) :
    ∃ v : Euc2, ‖v‖ ≤ 1/4 ∧ c+R•v ∉ Z

theorem P1BGeometricHandoffV3.exists_shifted_handoff_avoiding
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (Z : OG.κ → Set Euc2) (hZ : ∀ k, (Z k).Finite) :
    ∃ (Q' : P1BGeometricHandoffV3 OG N₀ G_W) (v : OG.κ → Euc2),
      (∀ k, ‖v k‖ ≤ 1/4) ∧
      (∀ k, Q'.hitBase k = Q.hitBase k + Q.patchRadius k • v k) ∧
      (∀ k, Q'.hitBase k ∉ Z k) ∧
      (∀ k, Q'.patchRadius k = Q.patchRadius k / 2) ∧
      (∀ k, Q'.hitSphere k = Q.hitSphere k) ∧
      (∀ k, Q'.patch k = Q.patch k) ∧
      (∀ k, range (Q'.dual k).framing ⊆ range (Q.dual k).framing) ∧
      (∀ (k : OG.κ) (s : SphereS2) (w : ClosedD2),
        ∃ w' : ClosedD2, w'.1 = (1/2:ℝ) • w.1 + v k ∧
          (Q'.dual k).framing (s,w) = (Q.dual k).framing (s,w'))

theorem SmoothModelSurfaceStage4D.strictBaseCore_injOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) :
    InjOn (fun p : Euc2 => S.baseMap (euc2ProdToEuc4 (p,0)))
      (strictRootPuncturedBase S.toThickened.genus)

theorem SmoothModelHeight2Grope4D.finite_strictBaseRootHits
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K K' : Set M} {b : FramedDiskBoundary M K} {bD : FramedDiskBoundary M K'}
    (G : SmoothModelHeight2Grope4D b) (D : CInfFramedDisc bD)
    (hRootFin : {u : ClosedD2 | D.core u ∈ G.stage1.toThickened.coreSurface}.Finite) :
    {p : Euc2 | p ∈ strictRootPuncturedBase G.stage1.toThickened.genus ∧
      G.stage1.baseMap (euc2ProdToEuc4 (p,0)) ∈ range D.core}.Finite

theorem P1BGeometricHandoffV3.exists_shifted_handoff_avoiding_cap_hits
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {K' : Set M} {J : Type} [Finite J] {bD : J → FramedDiskBoundary M K'}
    (D : ∀ j, SmoothCap4D (bD j))
    (hRootFin : ∀ j, {u : ClosedD2 | (D j).disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite) :
    ∃ Q' : P1BGeometricHandoffV3 OG N₀ G_W,
      (∀ j, (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q'.hitBase k,0)) ∉ range (D j).disc.core) ∧
      (∀ l, range (Q'.dual l).framing ⊆ range (Q.dual l).framing) ∧
      (∀ l, Q'.patchRadius l = Q.patchRadius l / 2) ∧
      (∀ l, Q'.hitSphere l = Q.hitSphere l) ∧
      (∀ l, Q'.patch l = Q.patch l)
```

### BKKPR17_18CapExitParent4D.lean

```lean
lemma capExitModelDom_open : IsOpen capExitModelDom :=
  basisFramedTransportDom_open.preimage (contDiff_affDisc4D 0 (3/4)).continuous

private lemma capExit_aff_fst_norm (z : Euc4) :
    ‖(euc4ToEuc2Prod (affDisc4D 0 (3/4) z)).1‖ =
      (3/4 : ℝ) * ‖(euc4ToEuc2Prod z).1‖

theorem capExitModelDom_of_band {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖)
    (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5/4)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    z ∈ capExitModelDom

theorem capExitModel4D_injOn (side : Bool) :
    InjOn (capExitModel4D side) capExitModelDom

theorem capExitModel4D_bijective_fderiv (side : Bool) {z : Euc4} (hz : z ∈ capExitModelDom) :
    Function.Bijective (fderiv ℝ (capExitModel4D side) z)

theorem capExitModel4D_mem_torus (side : Bool) {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖)
    (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5/4)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    capExitModel4D side z ∈ modelPuncturedTorus4D

theorem capExitModel4D_mem_torusInt (side : Bool) {z : Euc4}
    (hlo : 1 < ‖(euc4ToEuc2Prod z).1‖)
    (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5/4)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    capExitModel4D side z ∈ modelPuncturedTorus4DInt

theorem capExitModel4D_seam (side : Bool) (p : attachingRegion) :
    capExitModel4D side (handleToEuc4 p.1) =
      if side then torusBasisBMap p else torusBasisAMap p

theorem capExit_relative_radial_positive
    {U : Set Euc4} {T : Euc4 → Euc4} {ρ : ℝ}
    (hU : IsOpen U) (hρ : 0 < ρ)
    (hK : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ U)
    (hcd : ContDiffOn ℝ ∞ T U)
    (hT : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z)
    {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ)
    (hinj : Injective (fderiv ℝ T z))
    (hin : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(euc4ToEuc2Prod (T (z-t•collarRadUnit z))).1‖ < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      1 < ‖(euc4ToEuc2Prod (T (z+t•collarRadUnit z))).1‖

theorem SmoothCap4D.eventually_exit_into_parent
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_cap : FramedDiskBoundary M K} (D : SmoothCap4D b_cap)
    (hboundary : ∀ p : attachingRegion, b_cap.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (θ : BoundaryS1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), D.zeroSheetPush ((1+t)•θ.1) ∈ S.toThickened.intSet
```

### BKKPR17_18CapToParentCore4D.lean

```lean
theorem capToCoreBand_subset_dom : capToCoreBand ⊆ capExitModelDom

theorem capToCoreBand_mem_torus (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand) :
    capExitModel4D side z ∈ modelPuncturedTorus4D

theorem capToCoreOut_mem_thickening (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand) :
    capToCoreOut S j side z ∈ S.toThickened.thickening

theorem capToCoreOut_mem_core_imp_end (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand)
    (hc : capToCoreOut S j side z ∈ S.toThickened.coreSurface) : z ∈ capToCoreEnd

theorem SmoothCap4D.exists_capToParentCore
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_cap : FramedDiskBoundary M K} (D : SmoothCap4D b_cap)
    (hboundary : ∀ p : attachingRegion, b_cap.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V Z : Set M) (hVo : IsOpen V) (hZc : IsClosed Z) (hKc : IsClosed K)
    (hD : range D.disc.framing ⊆ V \ Z)
    (hBand : capToCoreOut S j side '' capToCoreBand ⊆ V \ Z) :
    ∃ (b' : FramedDiskBoundary M K) (C : SmoothCap4D b'),
      (∀ p : attachingRegion, b'.map p = capToCoreOut S j side (capToCoreScale (handleToEuc4 p.1))) ∧
      range C.disc.framing ⊆ V \ Z ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.coreSurface ∧
      (∀ θ : BoundaryS1, C.disc.core (boundaryS1ToD2 θ) =
        basisCoreTransport S j side (θ,⟨0,by constructor <;> norm_num⟩)) ∧
      (∀ u : ClosedD2, ‖(u : Euc2)‖ ≤ 1/2 →
        C.disc.core u = D.zeroSheetPush ((4/3 : ℝ) • u.1))
```

### BKKPR17_18CoreFixedNormalThinning4D.lean

```lean
theorem CInfFramedDisc.exists_coreFixed_strictNormalThinning
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hDbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ D' : CInfFramedDisc b,
      range D'.framing ⊆ range D.framing ∧
      D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ D.framing '' handleInterior ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ p : attachingRegion, D'.framing p.1 = D.framing p.1) ∧
      discCoreMap4D D' = discCoreMap4D D ∧ (∀ u : ClosedD2, D'.core u = D.core u)
```

### BKKPR17_18TripleFreeCaps4D.lean

```lean
theorem exists_tripleFree_transverse_discFamily
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (n : ℕ)
    (b : Fin n → FramedDiskBoundary M K) (D : ∀ i, CInfFramedDisc (b i))
    (hDbij : ∀ i (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D i).extMap (handleToEuc4 p)) ∘ (D i).extMap) (handleToEuc4 p)))
    (hDint : ∀ i, Disjoint ((D i).framing '' handleInterior) (range (b i).map))
    (hDbdy : ∀ i j, i ≠ j → Disjoint (range (D i).framing) (range (b j).map))
    (hDopen : ∀ i (x y : ClosedD2), x ≠ y → (D i).core x = (D i).core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (hDself : ∀ i (x y : ClosedD2), x ≠ y → (D i).core x = (D i).core y →
      manifoldTransverseSign4D orient (discCoreMap4D (D i)) (discCoreMap4D (D i)) x.1 y.1 ≠ 0) :
    ∃ C : ∀ i, CInfFramedDisc (b i),
      (∀ i, range (C i).framing ⊆ range (D i).framing) ∧
      (∀ i, (C i).framing '' handleInterior ⊆ (D i).framing '' handleInterior) ∧
      (∀ i (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((C i).extMap (handleToEuc4 p)) ∘ (C i).extMap) (handleToEuc4 p))) ∧
      (∀ i (x y : ClosedD2), x ≠ y → (C i).core x = (C i).core y →
        ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1) ∧
      (∀ i j (x y : ClosedD2), (i,x) ≠ (j,y) → (C i).core x = (C j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D (C i)) (discCoreMap4D (C j)) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧
        (C i).core p.1 = (C j).core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i,x) ≠ (j,y) → (i,x) ≠ (k,z) → (j,y) ≠ (k,z) →
        (C i).core x = (C j).core y → (C i).core x ≠ (C k).core z)
```

### OAIV3TripleFreeCaps4D.lean

```lean
theorem V3PreparedTransverseCaps.exists_preparedTripleFreeCaps (T : V3PreparedTransverseCaps Q k) :
    Nonempty (V3PreparedTripleFreeCaps T)

theorem self_transverse (i : Height2CapIndex (G_W k)) (x y : ClosedD2) (hne : x ≠ y) :
    IsManifoldTransverseAt 4 (discCoreMap4D (C.cap i).disc) (discCoreMap4D (C.cap i).disc) x.1 y.1

theorem pair_transverse (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) (x y : ClosedD2) :
    IsManifoldTransverseAt 4 (discCoreMap4D (C.cap i).disc) (discCoreMap4D (C.cap j).disc) x.1 y.1

theorem self_core_pair_finite (i : Height2CapIndex (G_W k)) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C.cap i).disc.core p.1 = (C.cap i).disc.core p.2}.Finite

theorem mutual_core_pair_finite (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    {p : ClosedD2 × ClosedD2 | (C.cap i).disc.core p.1 = (C.cap j).disc.core p.2}.Finite

theorem self_parameter_finite (i : Height2CapIndex (G_W k)) :
    {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (C.cap i).zeroSheetPush u = (C.cap i).zeroSheetPush v}.Finite

theorem cross_parameter_finite (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    {u : Euc2 | u ∈ ClosedD2 ∧ (C.cap i).zeroSheetPush u ∈ range (C.cap j).disc.core}.Finite

theorem mutual_crossing_simple (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    ∀ u ∈ ClosedD2, (C.cap i).zeroSheetPush u ∈ range (C.cap j).disc.core →
      ∀ v ∈ ClosedD2, (C.cap i).zeroSheetPush u = (C.cap i).zeroSheetPush v → v = u

theorem boundary_avoids_other_core (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    ∀ u ∈ BoundaryS1, (C.cap i).zeroSheetPush u ∉ range (C.cap j).disc.core

structure V3PreparedTripleFreeCaps (T : V3PreparedTransverseCaps Q k) where
  cap : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)
  frame_subset : ∀ i, range (cap i).disc.framing ⊆ range (T.cap i).disc.framing
  open_subset : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    (T.cap i).disc.framing '' handleInterior
  attaching_eq : ∀ i (p : attachingRegion), (cap i).disc.framing p.1 = (T.cap i).disc.framing p.1
  cap_sub : ∀ i, range (cap i).disc.framing ⊆ N₀ k
  cap_open_int : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)
  cap_open_ext : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ
  cap_open_body : ∀ i l, Disjoint ((cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_foreign_body : ∀ i l, k ≠ l → Disjoint (range (cap i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_dual : ∀ i l, Disjoint (range (cap i).disc.framing) (range (Q.dual l).framing)
  cap_bdy_disjoint_other : ∀ i j, i ≠ j → Disjoint (range (cap i).disc.framing) (range (height2CapBoundary (G_W k) j).map)
  cap_sign : ∀ i j (x y : ClosedD2), (i,x) ≠ (j,y) → (cap i).disc.core x = (cap j).disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (cap i).disc) (discCoreMap4D (cap j).disc) x.1 y.1 ≠ 0
  cap_finite : ∀ i j, {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧
    (cap i).disc.core p.1 = (cap j).disc.core p.2}.Finite
  cap_no_triple : ∀ i j l (x y z : ClosedD2), (i,x) ≠ (j,y) → (i,x) ≠ (l,z) → (j,y) ≠ (l,z) →
    (cap i).disc.core x = (cap j).disc.core y → (cap i).disc.core x ≠ (cap l).disc.core z
```

### BKKPR17_18WholeCapThinning4D.lean

```lean
theorem SmoothCap4D.exists_thinning_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {V : Set M} (hVo : IsOpen V)
    (hV : range C.disc.core ∪ range b.map ⊆ V) :
    ∃ C' : SmoothCap4D b, range C'.disc.framing ⊆ V ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      ∃ r : ℝ, r < 1 ∧ ∀ p : StandardHandle, r ≤ ‖(p.1 : Euc2)‖ →
        C'.disc.framing p = C.disc.framing p

theorem exists_separated_caps_of_coreBoundary_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {I : Type} (b : I → FramedDiskBoundary M K)
    (C : ∀ i, SmoothCap4D (b i))
    (hLF : LocallyFinite fun i => range (C i).disc.framing)
    (hDisj : Pairwise fun i j => Disjoint
      (range (C i).disc.core ∪ range (b i).map)
      (range (C j).disc.core ∪ range (b j).map)) :
    ∃ E : ∀ i, SmoothCap4D (b i),
      Pairwise (fun i j => Disjoint (range (E i).disc.framing) (range (E j).disc.framing)) ∧
      LocallyFinite (fun i => range (E i).disc.framing) ∧
      (∀ i, range (E i).disc.framing ⊆ range (C i).disc.framing) ∧
      (∀ i, (E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ i, discCoreMap4D (E i).disc = discCoreMap4D (C i).disc) ∧
      (∀ i u, (E i).disc.core u = (C i).disc.core u)
```

### OAIV3BalancedCapSeparation4D.lean

```lean
theorem V3BalancedCoreCaps.exists_separatedFrames
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} (B : V3BalancedCoreCaps Q)
    (hLF : LocallyFinite N₀) :
    ∃ E : V3BalancedCoreCaps Q,
      Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)) ∧
      LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (E.cap j.1 j.2).disc.framing) ∧
      (∀ k i, discCoreMap4D (E.cap k i).disc = discCoreMap4D (B.cap k i).disc)

structure V3BalancedCoreCaps (Q : P1BGeometricHandoffV3 OG N₀ G_W) where
  cap : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i)
  cap_sub : ∀ k i, range (cap k i).disc.framing ⊆ N₀ k
  cap_open_int : ∀ k i, (cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)
  cap_open_ext : ∀ k i, (cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ
  cap_open_body : ∀ k i l, Disjoint ((cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_foreign_body : ∀ k i l, k ≠ l → Disjoint (range (cap k i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_dual : ∀ k i l, Disjoint (range (cap k i).disc.framing) (range (Q.dual l).framing)
  coreBoundary_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
    Disjoint (range (cap j.1 j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map)
      (range (cap j'.1 j'.2).disc.core ∪ range (height2CapBoundary (G_W j'.1) j'.2).map))
  cap_sign : ∀ k i (u v : ClosedD2), u ≠ v → (cap k i).disc.core u = (cap k i).disc.core v →
    manifoldTransverseSign4D P.orient (discCoreMap4D (cap k i).disc) (discCoreMap4D (cap k i).disc) u.1 v.1 ≠ 0
  cap_finite : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
    (cap k i).disc.core p.1 = (cap k i).disc.core p.2}.Finite
  cap_no_triple : ∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (cap k i).disc.core x = (cap k i).disc.core y → (cap k i).disc.core x ≠ (cap k i).disc.core z
  cap_balance : ∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0

def P1BHeight2CoreCapSeparationV3 : Prop :=
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
      (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
      (_Ctf : ∀ k, V3PreparedTripleFreeCaps (Cgen k))
      (Ncopy : OG.κ → Set M)
      (_hNcopy_sub : ∀ k, Ncopy k ⊆ N₀ k)
      (_hNcopy_foreign : ∀ k l, k ≠ l → Disjoint (Ncopy k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hFactory : ∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (Ncopy k)),
      Nonempty (V3BalancedCoreCaps Q)
```

### OAISeparatedGeometricTowerAssemblyV3_4D.lean

```lean
theorem P1BPreparedGeometricTowerAssemblyV3_of_separated
    (hSep : P1BHeight2CoreCapSeparationV3)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3) :
    P1BPreparedGeometricTowerAssemblyV3

def P1BSeparatedGeometricTowerAssemblyV3 : Prop :=
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (H : OG.κ → C(ClosedD2 × ClosedD2,M))
          (_hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
            H k (boundaryS1ToD2 z,v) =
              (G_W k).stage1.baseMap
                (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1,z.1)))
          (_hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k))
          (_hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt)
          (_hH_body : ∀ k (v : ClosedD2),
            range (fun u : ClosedD2 => H k (u,v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
              range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z,v)))
          (_hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening)
          (_hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening)
          (_hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap))
          (W : OG.κ → Set Euc4) (inv : OG.κ → M → Euc4)
          (_hW_open : ∀ k, IsOpen (W k))
          (_hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k)
          (_hW_sub : ∀ k, W k ⊆ Q.collarDomain k)
          (_hW_inj : ∀ k, InjOn (Q.collarExt k) (W k))
          (_hW_image : ∀ k, IsOpen (Q.collarExt k '' W k))
          (_hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k))
          (_hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z)
          (_hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y)
          (_hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1)
          (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
          (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
          (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
          (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
          (_hCA_disj : ∀ k j, Disjoint
            ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCB_disj : ∀ k j, Disjoint
            ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hNlf : LocallyFinite N₀)
          (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
            ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map))
          (D : ∀ k : OG.κ, ClosedD2 → C(ClosedD2,M))
          (_hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D k v (boundaryS1ToD2 z) =
            (G_W k).stage1.baseMap
              (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1,z.1)))
          (_hD_sub : ∀ k v, range (D k v) ⊆ interior (N₀ k))
          (_hD_obs : ∀ k v, Disjoint (range (D k v)) OG.obstacleWExt)
          (_hD_proper : ∀ k v, Disjoint ((D k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
            (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D k v))
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_caps : ∀ k v l, Disjoint (range (D k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hD_col : ∀ k v, Disjoint (range (D k v)) (range (OG.outerCollar k).collarMap))
          (E : V3BalancedCoreCaps Q)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (_hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
            range (E.cap j.1 j.2).disc.framing)),
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            ∃ C : OG.κ → OAIInwardTowerChart M,
              (∀ k, (C k).V ⊆ A k) ∧
              (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
                ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)))
```

### BKKPR17_18RelativeGenericCap4D.lean

```lean
theorem exists_relative_genericCap_for_fixedGuides
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {n : ℕ} {bF : Fin n → FramedDiskBoundary M K}
    (F : ∀ j, CInfFramedDisc (bF j))
    (V Z Z_avoid : Set M) (hVo : IsOpen V)
    (hD_V : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V)
    (hVK : Disjoint V K) (hVb : Disjoint V (range b.map))
    (hVF : ∀ j, Disjoint V (range (bF j).map))
    (hFb : ∀ j, Disjoint (range (F j).framing) (range b.map))
    (hVZ : Disjoint V Z) (hbZ : Disjoint (range b.map) Z)
    (hZfin : Z_avoid.Finite) (hZb : Disjoint Z_avoid (range b.map)) :
    ∃ D' : SmoothCap4D b,
      range D'.disc.framing ⊆ V ∪ range b.map ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      (∀ p : attachingRegion, D'.disc.framing p.1 = D.disc.framing p.1) ∧
      Disjoint (range D'.disc.framing) Z ∧ Disjoint (range D'.disc.core) Z_avoid ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}.Finite ∧
      (∀ j (x y : ClosedD2), D'.disc.core x = (F j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (F j)) x.1 y.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (F j).core p.2}.Finite) ∧
      (∀ j, Disjoint (range D'.disc.framing) (range (bF j).map)) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → D'.disc.core x = D'.disc.core y → D'.disc.core x ≠ (F j).core z) ∧
      (∀ j (y : Euc2), y ∈ ClosedD2 → discCoreMap4D D'.disc y ∈ range (F j).core →
        ∀ x : ClosedD2, D'.disc.core x = discCoreMap4D D'.disc y → x.1 = y)
```

### BKKPR17_18LocalGuideCoverage4D.lean

```lean
theorem exists_local_framedGuide_of_isolated_sheet_crossing
    {A S B : Set M} (hAc : IsClosed A) (hBc : IsClosed B)
    {x : M} (hxA : x ∈ A) (hxS : x ∈ S) (hxB : x ∉ B)
    (hAS : (A ∩ S).Finite)
    (H : Euc4 → M) (W₀ : Set Euc4) (p : Euc2)
    (hWo : IsOpen W₀) (hWp : euc2ProdToEuc4 (p,0) ∈ W₀)
    (hHx : H (euc2ProdToEuc4 (p,0)) = x)
    (hHcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H W₀)
    (hHbij : ∀ z ∈ W₀, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z))
    (hHinj : InjOn H W₀)
    (hHK : Disjoint (H '' W₀) K)
    (hHS : ∀ z ∈ W₀, H z ∈ S ↔ (euc4ToEuc2Prod z).2 = 0) :
    ∃ (bF : FramedDiskBoundary M K) (F : CInfFramedDisc bF) (O : Set M),
      IsOpen O ∧ x ∈ O ∧ S ∩ O ⊆ range F.core ∧ range F.core ⊆ S ∧
      Disjoint (range bF.map) A ∧ Disjoint (range F.framing) B ∧
      Injective F.framing ∧
      (∀ z : StandardHandle, Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 z)) ∘ F.extMap) (handleToEuc4 z))) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ u : ClosedD2,
        euc2ProdToEuc4 (p+r • u.1,0) ∈ W₀ ∧ F.core u = H (euc2ProdToEuc4 (p+r • u.1,0))

theorem exists_finite_framedGuides_of_sheet_crossings
    {A S B : Set M} (hAc : IsClosed A) (hBc : IsClosed B)
    (hAB : Disjoint (A ∩ S) B) (hAS : (A ∩ S).Finite)
    (hcharts : ∀ x ∈ A ∩ S, ∃ (H : Euc4 → M) (W : Set Euc4) (p : Euc2),
      IsOpen W ∧ euc2ProdToEuc4 (p,0) ∈ W ∧ H (euc2ProdToEuc4 (p,0)) = x ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H W ∧
      (∀ z ∈ W, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z)) ∧
      InjOn H W ∧ Disjoint (H '' W) K ∧
      (∀ z ∈ W, H z ∈ S ↔ (euc4ToEuc2Prod z).2 = 0)) :
    ∃ (n : ℕ) (bF : Fin n → FramedDiskBoundary M K) (F : ∀ j, CInfFramedDisc (bF j))
      (O : Fin n → Set M),
      (∀ j, IsOpen (O j)) ∧ A ∩ S ⊆ ⋃ j, O j ∧
      (∀ j, S ∩ O j ⊆ range (F j).core) ∧
      (∀ j, range (F j).core ⊆ S) ∧
      (∀ j, Disjoint (range (bF j).map) A) ∧
      (∀ j, Disjoint (range (F j).framing) B) ∧
      (∀ j, Injective (F j).framing) ∧
      (∀ j (z : StandardHandle), Bijective
        (fderiv ℝ (chartAt Euc4 ((F j).extMap (handleToEuc4 z)) ∘ (F j).extMap) (handleToEuc4 z)))
```

### BKKPR17_18RelativeCapArcPushDown4D.lean

```lean
theorem SmoothCap4D.exists_pushDown_coreCrossing_avoiding_finite
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (A V Z N : Set M) (hAclosed : IsClosed A) (hVo : IsOpen V)
    (hVN : V ⊆ N) (hVZ : Disjoint V Z)
    (B : Set Euc2) (hB : B.Finite)
    (hD_V : ∀ u ∈ ClosedD2, u ∉ B → D.zeroSheetPush u ∈ V)
    (u₀ u_end : Euc2) (hu₀ : ‖u₀‖ < 1) (hu_end : ‖u_end‖ = 1)
    (hu₀B : u₀ ∉ B) (hu_endB : u_end ∉ B)
    (hHit : D.zeroSheetPush u₀ ∈ A) (hEnd : D.zeroSheetPush u_end ∉ A)
    (hSingle₀ : ∀ v ∈ ClosedD2, D.zeroSheetPush u₀ = D.zeroSheetPush v → v = u₀)
    (hSelfFin : {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      D.zeroSheetPush u = D.zeroSheetPush v}.Finite)
    (hCrossFin : {u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ A}.Finite) :
    ∃ (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      1 < ‖u_exit‖ ∧ D.zeroSheetPush u_exit ∈ V ∧ D.zeroSheetPush u_exit ∉ range D.disc.core ∧
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
      Φ (D.zeroSheetPush u₀) = D.zeroSheetPush u_exit ∧
      (Φ '' A) ∩ range D.disc.core = (A ∩ range D.disc.core) \ {D.zeroSheetPush u₀}

theorem SmoothCap4D.exists_pushDown_smoothCap_coreCrossing_avoiding_finite
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K_D K_C : Set M} {b_D : FramedDiskBoundary M K_D} {b_C : FramedDiskBoundary M K_C}
    (D : SmoothCap4D b_D) (C : SmoothCap4D b_C)
    (V Z N : Set M) (hVo : IsOpen V) (hVN : V ⊆ N) (hVZ : Disjoint V Z)
    (B : Set Euc2) (hB : B.Finite)
    (hD_V : ∀ u ∈ ClosedD2, u ∉ B → D.zeroSheetPush u ∈ V)
    (hCN : range C.disc.framing ⊆ N)
    (hNK : Disjoint N K_C) (hBZ : range b_C.map ⊆ Z)
    (u₀ u_end : Euc2) (hu₀ : ‖u₀‖ < 1) (hu_end : ‖u_end‖ = 1)
    (hu₀B : u₀ ∉ B) (hu_endB : u_end ∉ B)
    (hHit : D.zeroSheetPush u₀ ∈ range C.disc.core) (hEnd : D.zeroSheetPush u_end ∉ range C.disc.core)
    (hSingle₀ : ∀ v ∈ ClosedD2, D.zeroSheetPush u₀ = D.zeroSheetPush v → v = u₀)
    (hSelfFin : {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      D.zeroSheetPush u = D.zeroSheetPush v}.Finite)
    (hCrossFin : {u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ range C.disc.core}.Finite) :
    ∃ (C' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      1 < ‖u_exit‖ ∧ D.zeroSheetPush u_exit ∈ V ∧ D.zeroSheetPush u_exit ∉ range D.disc.core ∧
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = C.disc.framing p.1) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧ range C'.disc.framing ⊆ N ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      Φ (D.zeroSheetPush u₀) = D.zeroSheetPush u_exit ∧
      range C'.disc.core ∩ range D.disc.core =
        (range C.disc.core ∩ range D.disc.core) \ {D.zeroSheetPush u₀}
```

### BKKPR17_18RelativeIteratedCapPushDown4D.lean

```lean
theorem SmoothCap4D.exists_pushDown_allSimpleCoreCrossings_avoiding_finite
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K_D K_C : Set M} {b_D : FramedDiskBoundary M K_D} {b_C : FramedDiskBoundary M K_C}
    (D : SmoothCap4D b_D) (C : SmoothCap4D b_C)
    (V Z N : Set M) (hVo : IsOpen V) (hVN : V ⊆ N) (hVZ : Disjoint V Z)
    (B : Set Euc2) (hB : B.Finite)
    (hD_V : ∀ u ∈ ClosedD2, u ∉ B → D.zeroSheetPush u ∈ V)
    (hCN : range C.disc.framing ⊆ N)
    (hCrossBad : ∀ u ∈ ClosedD2, D.zeroSheetPush u ∈ range C.disc.core → u ∉ B)
    (u_end : Euc2) (huend1 : ‖u_end‖ = 1) (huendB : u_end ∉ B)
    (hNK : Disjoint N K_C) (hBZ : range b_C.map ⊆ Z)
    (hBd : ∀ u ∈ BoundaryS1, D.zeroSheetPush u ∉ range C.disc.core)
    (hSingle : ∀ u ∈ ClosedD2, D.zeroSheetPush u ∈ range C.disc.core →
      ∀ v ∈ ClosedD2, D.zeroSheetPush u = D.zeroSheetPush v → v = u)
    (hSelfFin : {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      D.zeroSheetPush u = D.zeroSheetPush v}.Finite)
    (hCrossFin : {u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ range C.disc.core}.Finite) :
    ∃ (C' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M),
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = C.disc.framing p.1) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧ range C'.disc.framing ⊆ N ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      Disjoint (range C'.disc.core) (range D.disc.core) ∧
      (∀ T ⊆ Z, range C'.disc.core ∩ T = range C.disc.core ∩ T)
```

### BKKPR17_18PushDownAcrossCaps4D.lean

```lean
theorem SmoothCap4D.exists_pushDown_across_fixedCaps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K_D K_C : Set M} {b_C : FramedDiskBoundary M K_C}
    {I : Type} [Finite I] {b : I → FramedDiskBoundary M K_D}
    (D : ∀ i, SmoothCap4D (b i)) (C : SmoothCap4D b_C)
    (N Z₀ : Set M) (hNo : IsOpen N) (hZc : IsClosed Z₀)
    (hNK : Disjoint N K_C) (hCN : range C.disc.framing ⊆ N)
    (hCB : range b_C.map ⊆ Z₀)
    (hDN : ∀ i, range (D i).disc.core ⊆ N)
    (hDZfin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ Z₀}.Finite)
    (hCZ : ∀ i, Disjoint (range C.disc.core ∩ range (D i).disc.core) Z₀)
    (hEndZ : ∀ i, (D i).zeroSheetPush basePointS1.1 ∉ Z₀)
    (hEndOther : ∀ i j, i ≠ j →
      (D i).zeroSheetPush basePointS1.1 ∉ range (D j).disc.core)
    (hBd : ∀ i u, u ∈ BoundaryS1 → (D i).zeroSheetPush u ∉ range C.disc.core)
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (D i).zeroSheetPush u = (D i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧
      (D i).zeroSheetPush u ∈ range C.disc.core}.Finite)
    (hOtherFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (D i).zeroSheetPush u ∈ range (D j).disc.core}.Finite)
    (hSingle : ∀ i u, u ∈ ClosedD2 → (D i).zeroSheetPush u ∈ range C.disc.core →
      ∀ v ∈ ClosedD2, (D i).zeroSheetPush u = (D i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j, i ≠ j →
      Disjoint (range C.disc.core ∩ range (D i).disc.core) (range (D j).disc.core)) :
    ∃ (C' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M),
      (∀ x ∉ N, Φ x = x) ∧ (∀ x ∈ Z₀, Φ x = x) ∧ MapsTo Φ N N ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧ range C'.disc.framing ⊆ N ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ i, Disjoint (range C'.disc.core) (range (D i).disc.core)) ∧
      (∀ T ⊆ Z₀, range C'.disc.core ∩ T = range C.disc.core ∩ T)
```

### BKKPR17_18FiniteCoreCapSeparation4D.lean

```lean
theorem exists_finite_coreSeparatedCaps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {I : Type} [Finite I] (b : I → FramedDiskBoundary M K)
    (C : ∀ i, SmoothCap4D (b i))
    {N : Set M} (hNo : IsOpen N) (hNK : Disjoint N K)
    (hCN : ∀ i, range (C i).disc.framing ⊆ N)
    (hBoundary : ∀ i j, i ≠ j → Disjoint (range (C i).disc.core) (range (b j).map))
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (C i).zeroSheetPush u = (C i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (C i).zeroSheetPush u ∈ range (C j).disc.core}.Finite)
    (hSingle : ∀ i j, i ≠ j → ∀ u ∈ ClosedD2,
      (C i).zeroSheetPush u ∈ range (C j).disc.core →
      ∀ v ∈ ClosedD2, (C i).zeroSheetPush u = (C i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Disjoint (range (C i).disc.core ∩ range (C j).disc.core) (range (C l).disc.core)) :
    ∃ (E : ∀ i, SmoothCap4D (b i)) (Φ : I → SmoothDiffeo4D M),
      Pairwise (fun i j => Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N) ∧
      (∀ i x, x ∉ N → Φ i x = x) ∧
      (∀ i (p : attachingRegion), Φ i ((b i).map p) = (b i).map p) ∧
      (∀ i p, (E i).disc.framing p = Φ i ((C i).disc.framing p)) ∧
      (∀ i u, (E i).disc.core u = Φ i ((C i).disc.core u))
```

### OAIV3LocalCoreCapSeparation4D.lean

```lean
theorem height2CapBoundary_disjoint_rootThickening
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    Disjoint (range (height2CapBoundary G i).map) G.stage1.toThickened.thickening

theorem V3PreparedTripleFreeCaps.exists_localCoreSeparatedCaps
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    {T : V3PreparedTransverseCaps Q k} (F : V3PreparedTripleFreeCaps T)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ l l', Disjoint (N₀ l) ((OG.outerCollar l').collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ l l', l ≠ l' → Disjoint (N₀ l) (range (OG.outerCollar l').collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hLF : LocallyFinite N₀) :
    ∃ (E : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i))
      (Φ : Height2CapIndex (G_W k) → SmoothDiffeo4D M),
      Pairwise (fun i j => Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ interior (N₀ k)) ∧
      (∀ i, Disjoint (range (E i).disc.framing) OG.obstacleWExt) ∧
      (∀ i, Disjoint (range (E i).disc.framing) (G_W k).stage1.toThickened.thickening) ∧
      (∀ i l, k ≠ l → Disjoint (range (E i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, Disjoint (range (E i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ i p, (E i).disc.framing p = Φ i ((F.cap i).disc.framing p)) ∧
      (∀ i u, (E i).disc.core u = Φ i ((F.cap i).disc.core u)) ∧
      (∀ i u v, (E i).disc.core u = (E i).disc.core v ↔ (F.cap i).disc.core u = (F.cap i).disc.core v)
```


# Decision 18 pause checkpoint — 2026-12-05T14:50Z

The lead's decision 18 (user-requested project pause after the running
sessions end) supersedes the continuation instruction to work until
closure. All three internal helper sessions have stopped. No new
residual or file was started after the pause direction was read. The
acceptance proof has NOT been changed since the compiled third V3
split (14:23Z).

## Exact outstanding frontier

- `P1BHeight2CoreCapSeparationV3` — definition
  `Poincare4DModern/Core/OAIV3BalancedCapSeparation4D.lean:134`.
  Needs genuine local upper-stage/body cleanup and signed balanced
  height-raising/sequential contraction; global cross-Whitney
  separation in control. The input is the selected V3 geometry plus
  triple-free caps and internal transverse-copy factory. The proved
  `exists_localCoreSeparatedCaps` gives within each label actual
  pairwise disjoint cap **cores** in interior N₀, completely avoiding
  root thickening, foreign bodies, all dual frames and obstacles,
  but may meet local upper bodies; raw ambient slides preserve self
  coincidences and cannot be credited with balancing.

- `P1BSeparatedGeometricTowerAssemblyV3` — definition
  `Poincare4DModern/Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:20`.
  Needs actual selected OAI body chart and stage-3/4 compatible
  assembly on the supplied separated balanced caps; use A8's passed
  `kinkyDisc_oai_stage_chart_balanced` and P1C's gated selected
  downstream consumer. FAB2 owns body stages and assembly after
  A9 stops; P1C owns producing selected root supports (decision 17:
  `P1CPreparedRootTorusGeometry G`, current missing
  `P1CSelectedCrossingMeridianFills`) and second-layer work. The
  potential stronger pre-contraction transverse torus retention
  certificate is approved additively (decision 17), but V3 remains
  adopted until its new consumer, witness and gate pass. Do NOT
  change frozen hDET or assume an ambient small set lies in a chart.

## Last additional compiled theorems

- `BKKPR17_18ParallelDiscSigns4D.lean`, log
  `parallel-disc-signs-build.log`. `disc_framing_uniform_local_inj_v3`
  gives uniform near-diagonal full framing injection by compactness.
  `disc_parallelOffset_signs` gives **one common small offset bound**
  and exact sign-preserving bijection between each pair of independent
  constant normal offsets (including same-offset self intersections,
  excluding the diagonal as appropriate) and the original ordered
  double-point labels. This is the key signed geometry for positive
  and negative parallel copies in symmetric contraction. This is
  not yet the global sign-sum proof for the glued contraction; it
  does not count the arch or seam contributions.

- `BKKPR17_18StrictBaseSheetChart4D.lean`, log
  `strict-base-sheet-chart-build.log`:
  `SmoothModelHeight2Grope4D.exists_strictBase_sheetChart` is an
  actual local product chart with the root core iff zero normal.
- `BKKPR17_18RelativeStrictBaseGenericCap4D.lean`, final
  `pause-BKKPR17_18RelativeStrictBaseGenericCap4D.log`:
  `SmoothModelHeight2Grope4D.exists_relative_genericCap_strictBase`
  chooses finite actual strictly-based guide handles, thins and
  perturbs a moving cap with finite initial strict-base root hits,
  giving precisely the simple transverse finite input of the
  compiled iterated root tubing. Initial all-root-hit strictness
  is NOT derived; torus hits remain to transport.
- `BKKPR17_18PuncturedBaseArc4D.lean`, log
  `pause-BKKPR17_18PuncturedBaseArc4D.log`:
  `exists_puncturedBase_arc_to_boundary` is the actual smooth
  embedded path from a strict base point to arbitrary clear outer
  boundary point, avoiding finite bad parameters and closed
  punctures, with extension beyond the boundary.
- `OAISphereGlobalization4D.lean`, log
  `sphere-globalization-build.log`: all six theorems compiled,
  including `FramedImmersedSphere.exists_CInfFramedSphere_of_local_smooth_and_nullFill`.
  A genuine local smooth framed sphere with actual continuous
  3-ball null fill can be upgraded to a global regular-germ CInf
  sphere, preserving the entire local smooth full shell germ on
  an open neighborhood. The null fill is indispensable, not
  assumed for arbitrary glued spheres.

All final log axiom outputs are exactly
`[propext, Classical.choice, Quot.sound]`. These are internal
lemmas independent of the acceptance's still-open residuals.

## IN PROGRESS, NOT COMPILED

These source files contain written proof attempts, **not** credited
theorems. They are not imported by the acceptance files. No sorry
or extra axiom was inserted. The first error locations reflect the
last serial build at pause; consult the exact log for full goals.

| Core file | Last position / verification blocker | Build log |
|---|---|---|
| BKKPR17_18CapCleanCollarReparam4D.lean | first errors lines 25,29 (norm-coordinate rewrite), 62 (simplification mismatch), 97 (unsolved proof). Intended `exists_clean_coreCollar` at 120 and `exists_glueReadyReparam` at 197; full scripts present, no object credited. | pause-BKKPR17_18CapCleanCollarReparam4D.log |
| BKKPR17_18CapToParentCoreRelative4D.lean | `exists_capToParentCore_preserving` starts line 75, full 632-line draft. Must compile clean-collar reparam first. Uses strong annulus-injective seam glue, exact deep-core/A-intersection retention and finite self/cross parameters. | not run; dependency failed |
| BKKPR17_18CapNeighborhoodExit4D.lean | line 427: HasFDerivAt.comp_hasDerivAt argument-point/defeq mismatch in `exists_parent_exitNeighborhood`; actual one-sided open wedge, not merely previously proved radial-ray exit. | pause-BKKPR17_18CapNeighborhoodExit4D.log |
| BKKPR17_18CapTransportSeamClearance4D.lean | line 52 projection equality needs explicit .2 of inverse-product equality. Intended separation from every other old basis and every proper sibling cap. | pause-BKKPR17_18CapTransportSeamClearance4D.log |
| BKKPR17_18FiniteRootCrossings4D.lean | line 53 rootAngle_cd heartbeat timeout, cascading unknown constants at 59,71,126; line153 numeric inequality and further diagnostics in log. Main theorem starts 168, actual finite base+torus angular boxes, seam core excluded by dummy parameter/Sard. | pause-BKKPR17_18FiniteRootCrossings4D.log |
| BKKPR17_18StrictTorusSheetChart4D.lean | line46 isDefEq heartbeat timeout in torus rotation, line84 mismatch, 158 missing torusSheet_rotate (cascades). Main strict torus core iff starts 74, actual local sheet chart starts 140. | pause-BKKPR17_18StrictTorusSheetChart4D.log |
| OAIDoubledCapNullFill4D.lean | main theorem `SmoothModelSurfaceStage4D.exists_nativeDoubledCap_nullFill` starts line 328, full source 482 lines. Never built; globalization prerequisite now compiled. Explicit 3-ball null fill of UNSMOOTHED sphere consisting of the two normal-shifted opposite caps and the native linking annulus. Proves normal winding contracts through parent normal disk and radial pasted fill. | not run at pause |

Uncompiled downstream mathematical link: the smooth native seam gluing
must preserve the explicit prototype homotopy to the doubled-cap
sphere, with genuine regular local full normal shell; then
`exists_CInfFramedSphere_of_local_smooth_and_nullFill` provides
the actual internal dual to pipe upper-stage crossings off. The
existing `glueSmooth4DAlongSeamWithInner` theorem gives smooth
regular glue, but lacks a *homotopy* certificate. Its proof is
via convex collar interpolation in one local chart, so an additive
strengthening may record the interpolation and radial reparam
homotopy. Do not mistake existence of a sphere's two caps for a
nullhomotopy of their union.

**Single next step on resume:** repair the actual clean collar
reparam proof at the first error in
`BKKPR17_18CapCleanCollarReparam4D.lean:25`, build it, and compile
the dependent `exists_capToParentCore_preserving` as the controlled
target-cap extension with exact crossing retention. This is the
immediate missing input for pushing a chosen cap crossing through
its actual native parent seam; it does not by itself solve balance
or the residual. Continue the genuine parent-stage cleanup rather
than introducing another packaging residual.

## Final acceptance verification

`zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/P1B.lean`
and then `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/DET.lean`
are the sequential pause verification builds. Both exited 0.
Exact final logs `pause-acceptance-build.log`, `pause-det-build.log`:
```text
'Poincare4DModern.Accept.p1b_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.det_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The frozen hashes were rechecked at 14:51Z and match the lead's rules:
```text
b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498  Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridge5D.lean
20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533  Poincare4DModern/Core/TwoScaleDETInterface4D.lean
6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123  Poincare4DModern/Core/TwoScaleProp16Interface4D.lean
d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a  Poincare4DModern/Final/MasterReduction.lean
```

### BKKPR17_18ParallelDiscSigns4D — full compiled statements

```lean
lemma disc_framing_uniform_local_inj_v3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    ∃ (δ_inj ε_inj : ℝ), 0 < δ_inj ∧ 0 < ε_inj ∧ ε_inj ≤ 1 / 4 ∧
      ∀ (y₁ y₂ : ClosedD2) (v₁ v₂ : Euc 2),
        ‖(y₁ : Euc 2) - (y₂ : Euc 2)‖ < δ_inj → ‖v₁‖ < ε_inj → ‖v₂‖ < ε_inj →
        (y₁ ≠ y₂ ∨ v₁ ≠ v₂) → D.extMap (euc2ProdToEuc4 (y₁.1, v₁)) ≠ D.extMap (euc2ProdToEuc4 (y₂.1, v₂))

theorem disc_parallelOffset_signs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hint : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hS_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ v w : Euc2, ‖v‖ < ε → ‖w‖ < ε →
      ∃ e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ w) ∧
          discOffsetCore4D D v p.1.1 = discOffsetCore4D D w p.2.1},
        ∀ p, manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1
```

### BKKPR17_18StrictBaseSheetChart4D — full compiled statements

```lean
theorem SmoothModelHeight2Grope4D.exists_strictBase_sheetChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {p : Euc2}
    (hp : p ∈ strictRootPuncturedBase G.stage1.toThickened.genus) :
    ∃ (W : Set Euc4),
      IsOpen W ∧ euc2ProdToEuc4 (p,0) ∈ W ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G.stage1.baseMap W ∧
      (∀ z ∈ W, Bijective (fderiv ℝ
        (chartAt Euc4 (G.stage1.baseMap z) ∘ G.stage1.baseMap) z)) ∧
      InjOn G.stage1.baseMap W ∧
      Disjoint (G.stage1.baseMap '' W) K ∧
      (∀ z ∈ W, G.stage1.baseMap z ∈ G.stage1.toThickened.coreSurface ↔
        (euc4ToEuc2Prod z).2=0) ∧
      (∀ z ∈ W, (euc4ToEuc2Prod z).1 ∈ strictRootPuncturedBase G.stage1.toThickened.genus)
```

### BKKPR17_18RelativeStrictBaseGenericCap4D — full compiled statements

```lean
theorem SmoothModelHeight2Grope4D.exists_relative_genericCap_strictBase
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b b_D : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (orient : SmoothOrientation4D M)
    (D : SmoothCap4D b_D)
    (hFin : (range D.disc.core ∩ G.stage1.toThickened.coreSurface).Finite)
    (hStrict : ∀ u ∈ range D.disc.core ∩ G.stage1.toThickened.coreSurface,
      ∃ p ∈ strictRootPuncturedBase G.stage1.toThickened.genus,
        G.stage1.baseMap (euc2ProdToEuc4 (p,0))=u)
    (hBroot : Disjoint (range b_D.map) G.stage1.toThickened.thickening)
    (V Z Z_avoid : Set M) (hVo : IsOpen V)
    (hD_V : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V)
    (hVK : Disjoint V K) (hVb : Disjoint V (range b_D.map))
    (hVZ : Disjoint V Z) (hbZ : Disjoint (range b_D.map) Z)
    (hZfin : Z_avoid.Finite) (hZb : Disjoint Z_avoid (range b_D.map)) :
    ∃ D' : SmoothCap4D b_D,
      range D'.disc.framing ⊆ V ∪ range b_D.map ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      (∀ p : attachingRegion, D'.disc.framing p.1 = D.disc.framing p.1) ∧
      Disjoint (range D'.disc.framing) Z ∧ Disjoint (range D'.disc.core) Z_avoid ∧
      (∀ u : ClosedD2, D'.disc.core u ∈ G.stage1.toThickened.coreSurface →
        u.1 ∈ OpenD2 ∧ ∃ p ∈ strictRootPuncturedBase G.stage1.toThickened.genus,
          discCoreMap4D D'.disc u.1 = G.stage1.baseMap (euc2ProdToEuc4 (p,0)) ∧
          manifoldTransverseSign4D orient (discCoreMap4D D'.disc)
            (fun t : Euc2 => G.stage1.baseMap (euc2ProdToEuc4 (t,0))) u.1 p ≠ 0) ∧
      (∀ u : ClosedD2, D'.disc.core u ∈ G.stage1.toThickened.coreSurface →
        ∀ v : ClosedD2, D'.disc.core v = D'.disc.core u → v=u) ∧
      {u : ClosedD2 | D'.disc.core u ∈ G.stage1.toThickened.coreSurface}.Finite
```

### BKKPR17_18PuncturedBaseArc4D — full compiled statements

```lean
theorem exists_puncturedBase_arc_to_boundary {g : ℕ} (hg : 1≤g)
    {p q : Euc2} (hp : p∈strictRootPuncturedBase g) (hq : ‖q‖=1)
    {B : Set Euc2} (hB : B.Finite) (hpB : p∉B) (hqB : q∉B) :
    ∃ (γ : ℝ→Euc2) (δ : ℝ),
      0<δ ∧ ContDiff ℝ ∞ γ ∧ γ 0=p ∧ γ 1=q ∧
      Injective γ ∧ (∀ t, deriv γ t≠0) ∧
      (∀ t∈Ico (0:ℝ) 1, γ t∈strictRootPuncturedBase g) ∧
      (∀ t∈Ioc (1:ℝ) (1+δ),1<‖γ t‖) ∧
      Disjoint (γ '' Icc (0:ℝ) 1) B
```

### OAISphereGlobalization4D — full compiled statements

```lean
theorem exists_globalSmooth_germ_of_continuous_extension
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {k : ℕ} {f : Euc k → M} (hf : Continuous f)
    {K : Set (Euc k)} (hK : IsCompact K) {W : Set (Euc k)} (hW : IsOpen W) (hKW : K ⊆ W)
    (hfW : ContMDiffOn (𝓘(ℝ,Euc k)) (𝓘(ℝ,Euc4)) ∞ f W) :
    ∃ (g : Euc k → M) (V : Set (Euc k)),
      IsOpen V ∧ K ⊆ V ∧ ContMDiff (𝓘(ℝ,Euc k)) (𝓘(ℝ,Euc4)) ∞ g ∧ EqOn g f V

theorem exists_globalSmooth_productSphere_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {f : Euc3 × Euc2 → M} (hf : Continuous f)
    {K : Set (Euc3 × Euc2)} (hK : IsCompact K) {W : Set (Euc3 × Euc2)} (hW : IsOpen W) (hKW : K ⊆ W)
    (hfW : ContMDiffOn (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ f W) :
    ∃ (g : Euc3 × Euc2 → M) (V : Set (Euc3 × Euc2)),
      IsOpen V ∧ K ⊆ V ∧ ContMDiff (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ g ∧ EqOn g f V

lemma isCompact_sphereFrameShell : IsCompact sphereFrameShell :=
  (isCompact_sphere _ _).prod (isCompact_closedBall _ _)

private lemma sphereExt_radialNorm_dist {k : ℕ} (x : Euc k) (hx : 0 < ‖x‖)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖(R/‖x‖) • x‖ = R ∧ dist x ((R/‖x‖) • x) = |‖x‖-R|

theorem exists_sphereFrameShell_radialRoom {W : Set (Euc3 × Euc2)} (hW : IsOpen W)
    (hKW : sphereFrameShell ⊆ W) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧
      (∀ z : Euc3 × Euc2, 1-d ≤ ‖z.1‖ → ‖z.1‖ ≤ 1+d → ‖z.2‖ ≤ 1+d → z ∈ W)

theorem exists_continuous_sphere_extension_of_nullFill
    {M : Type} [TopologicalSpace M]
    {F : Euc3 × Euc2 → M} {W : Set (Euc3 × Euc2)}
    (hW : IsOpen W) (hKW : sphereFrameShell ⊆ W) (hF : ContinuousOn F W)
    (H : C(SphereFillBall3,M))
    (hH : ∀ s : SphereS2, H ⟨s.1,sphere_subset_closedBall s.2⟩ = F (s.1,0)) :
    ∃ (f : C(Euc3 × Euc2,M)) (V : Set (Euc3 × Euc2)),
      IsOpen V ∧ sphereFrameShell ⊆ V ∧ V ⊆ W ∧ EqOn f F V

theorem exists_globalSmooth_sphere_of_nullFill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {F : Euc3 × Euc2 → M} {W : Set (Euc3 × Euc2)}
    (hW : IsOpen W) (hKW : sphereFrameShell ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ F W)
    (H : C(SphereFillBall3,M))
    (hH : ∀ s : SphereS2, H ⟨s.1,sphere_subset_closedBall s.2⟩ = F (s.1,0)) :
    ∃ (g : Euc3 × Euc2 → M) (V : Set (Euc3 × Euc2)),
      IsOpen V ∧ sphereFrameShell ⊆ V ∧ ContMDiff (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ g ∧ EqOn g F V

theorem FramedImmersedSphere.exists_CInfFramedSphere_of_local_smooth_and_nullFill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (g : FramedImmersedSphere M K)
    (F : Euc3 × Euc2 → M) {W : Set (Euc3 × Euc2)}
    (hW : IsOpen W) (hKW : sphereFrameShell ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ F W)
    (hMatch : ∀ (s : SphereS2) (v : ClosedD2), F (s.1,v.1) = g.framing (s,v))
    (H : C(SphereFillBall3,M))
    (hH : ∀ s : SphereS2, H ⟨s.1,sphere_subset_closedBall s.2⟩ = g.core s) :
    ∃ (G : CInfFramedSphere M K) (V : Set (Euc3 × Euc2)),
      G.toFramedImmersedSphere = g ∧ IsOpen V ∧ sphereFrameShell ⊆ V ∧ EqOn G.extMap F V
```
