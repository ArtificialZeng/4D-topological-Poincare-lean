# Checkpoint — 2026-10-16

## Exact objective and current status

Prove EXACT `poincare_4d_topological` and submit/pass. User accepts complete
sorry-free Lean 4.35.0-rc3 or newer as fallback. Original theorem remains
ABSENT, no comparator/nanoda, upload or submission. Goal ACTIVE. Previous
turn was genuine progress (embedded actual boundary generator); this turn is
genuine progress too: actual flowboxes, an open real-three-dimensional
neighborhood containing the whole original circle, and actual full transverse
transitions on both sides of each port. No impasse or completion claim.
`sources/` read-only and untouched; reference tracked sources untouched.

Exact final target, without extra hypotheses:
```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

## Environment and authoritative unified verification

Own `formal435/` requires `../differential-geometry`. Prepend PATH with
`toolchains/lean-4.35.0-rc3-darwin_aarch64/bin/` from project root. Official
SHA-checked Lean 4.35.0-rc3; autoImplicit=false. Reference HEAD
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`; Mathlib
`c55e6e786f49471c72fbddbec5415808896aec1e`. Required closure only, not entire lib.
Frozen benchmark lean-eval `3f3786f3b4d9a4b64a5859b3036aca190cd25613`,
Lean 4.32.2 / Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`.
Required upstream closure direct4.32 probe failed Relative homology/+2 APIs;
`research/build432/`. Compactification endpoint independently passed 4.32.

FINAL unified **99 local modules / 4416 jobs / exit0 / zero warnings**.
**1603 actual declaration queries** passed; only `propext`, `Classical.choice`,
`Quot.sound`. No sorry/admit/new-axiom tokens in local proof code. All local
modules imported; all recorded proof hashes stable; upstream tracked clean.
The old 92 proof modules independently rehashed unchanged before integrating
the seven new modules. `research/build435/main-verification.json` records
verification_passed=true, full_original_theorem_proved=false, submitted=false,
comparator_run=false. Reproduce from root:
`python3 research/build435/verify-current.py`.
All proof sources frozen; all build handles terminal. Documentation changes
are outside the hashed proof sources. Do not treat build/query counts as
proof of the absent original target.

## Seven new modules, exact results and frozen source hashes

1. `BoundaryPhaseCoordinates` (supported), 29 public queries.
   Actual Phase=sphere0Complex1 homeomorphic to Circle; actual positive-radius
   scaling homeo. `phaseWindow c : Ioo(-pi)pi -> Phase` actual open embedding
   exp(c+u), centeredArgument inverse only on actual image window, not global
   continuous principal arg. `radiusWindow r hr c`, exact center I*r at pi/2,
   product interface. Same Phase as LocalPlumbingBoundary definitionally.
   SHA `67396955a33bf81c3b449b1b413c1c473f6de5292cdc5da2521efa0eef1c537b`.
2. `BoundaryLocalFlowbox` (cell), 69 public queries.
   Actual real3 shear/inverse around negative local arc. Graph
   g(t)=pi-t+2max(t-pi/2,0)-2max(t-3pi/2,0); t=mu-sigma,q=mu+sigma,
   sigma=(g(t)+u-t)/2, angles=(g(t)+u+t)/2 +/-v. Restrict actual sigma and
   phase-window margins, compose actual local boundary chart => open embedding.
   Positive straight box also actual open embedding. Full transverse physical
   formulas and exact left/phase/right zero-section identities. Original path
   speeds not silently replaced: localBoundaryPath_false_mem_range and
   localBoundaryPath_true_mem_range for 0<t<1 use actual Path.trans ranges,
   original injectivity excludes endpoint port parameters.
   SHA `4e6ea31fd8554caed94c6f3217f57d2f2ae42ad57b28109792a7c981bdf4c064`.
3. `BoundaryPortFlowbox` (geo), 60 public queries.
   Actual plane corner homeo ((t+abs t+u)/2,(t-abs t-u)/2), actual inverse;
   sideSign false=-1,true=1 and center iR produce two port L-corners. Actual
   annulus restriction and radius-window pi/2 give open real3 subset flowbox.
   Full transverse low physical/high outside formulas use actual normbase
   <=R or >=R, NOT t sign. Real width/4 box containment. Exact original
   left/right radial and outside path central formulas; flowbox_zero at each
   actual marked port. No smoothness claim for abs-corner homeomorphism.
   SHA `8144605e1afea1724d8d726f96222e6748468d23f352a5e43b37a72bc8100810`.
4. `BoundaryOutsideFlowbox` (root), 35 public queries.
   BaseSet: normbase<3 and both hole distances>R. Window misses all ports,
   full actual quotient image open. Actual boundary+base<3 forces normal=r,
   giving exact range of base x normalSphere actual boundary open embedding.
   Cartesian baseCoordinates(t,u)=1-2t+i(R+u), explicit inverse; actual normal
   radiusWindow pi/2 yields real3 open flowbox. Full transverse formula,
   zero section exactly original outside path for 0<t<1. Genuine uniform
   positive transverse rectangle for each compact interval [a,b] inside(0,1)
   via tube lemma; NOT an unrestricted strip at endpoints/deleted holes.
   SHA `015ece063b5ae0f3c616bd2cf2b28b23a870ad0d5b38c2d854724e476cf83622`.
5. `BoundaryGeneratorNeighborhood` (root), 43 queries incl chart constructors.
   Actual union of four flowbox ranges in BoundarySpace, open in ORIGINAL
   boundary subspace. Sources normalized to real3, E3 equiv by actual finrank,
   lift_openEmbedding gives chartedSpaceNeighborhood DEF dictionary on actual
   Neighborhood subtype, install letI. Original local/outside interiors and
   actual port-center identities prove entire original circleLoop contained.
   circleInNeighborhood exact forward value and closed embedding proved.
   This is NOT whole-boundary atlas, smooth atlas, neighborhood-circle hEq,
   disk bundle, periodic transverse product or solid torus.
   SHA `01ba6ed312902ba0590d404e52218f301d328cd173b5bd02b0636302c8fbe10e`.
6. `BoundaryLocalTransition` (supported), 32 public queries.
   Actual open LowSource b in Port.CoordinateSource b with normbase<R.
   Actual annulus implies normbase>r>0. sigma left=rho-r/right=r-rho;
   phases left(basePhase,normalPhase), right(twist normalPhase,twist basePhase).
   Actual continuous transition into LocalPlumbingBoundary.Source, full
   signed physical reconstruction and boundaryChart_transition =actualPortMap
   for EVERY transverse parameter. Derived actual open embedding, exact
   range and transitionHomeomorph onto actual range. canonicalBase/Normal and
   inverseCoordinates recover actual Cartesian port coordinate and angle;
   range-homeo inverse has these explicit readings. Argument only on window.
   SHA `d100f096e01296cff861f65864b73ea3d17b3c71d7d5a7919d1377dada042c03`.
7. `BoundaryOutsideTransition` (cell), 33 public queries.
   Actual high open source normbase>R; translated annulus AUTOMATICALLY satisfies
   root outside BaseSet incl other-hole and norm3 bounds. Actual ambient
   homeo: ((1-Re(center+baseMap))/2,Im(center+baseMap)-R,v), exact inverse
   Port.baseInverse(outsideBase-center), same v. overlapHomeomorph b : High b
   equiv actual outside annulus overlap, both continuous inverses. Whole
   actual boundary maps equal, equality iff actual coordinate transition,
   actual images equal, not just central sections.
   SHA `2b7d7739641f94f83bc96dd24251dfb65e81418fcda58b52c1f16c9042f1ff56`.

Full author build/public-axiom evidence under research/snake_case_module/;
Port query file also `research/BoundaryPortFlowboxAxiomAudit.lean`.
Seven independent semantic/direct-source Lean/key-axiom/hash reports:
`research/boundary-phase-coordinates-semantic-audit.md` (root reviews supported),
`research/boundary-local-flowbox-semantic-audit.md` (geo reviews cell),
`research/boundary-port-flowbox-semantic-audit.md` (supported reviews geo),
`research/boundary-outside-flowbox-semantic-audit.md` (supported reviews root),
`research/boundary-generator-neighborhood-semantic-audit.md` (geo reviews root),
`research/boundary-local-transition-semantic-audit.md` (cell reviews supported),
`research/boundary-outside-transition-semantic-audit.md` (geo reviews cell).
All pass, zero warnings, standard three axioms, frozen hashes unchanged.
No reviewer source edits. All three agents completed, no live theory/build jobs.

## Retained genuine foundation (do not redo)

STATUS.md and formal435/README.md describe all99modules. Original hypotheses
already give compactness, second countability, SC, puncture integral acyclicity,
SC and SCI, pi2=pi3=0 and all S2/S3 maps null. Exact original theorem iff
existence of Euclidean puncture. NOT full puncture contractibility: missing
Hurewicz/CW-type/Whitehead bridge, research/puncture_contractibility_gap/README.md.

Actual finite/alternating sphere shrinking and relative fixed-closed-set
shrinking are nested relation limits for cont surj STANDARD S4->STANDARD S4
with EXPLICIT HasFlatCellNeighborhoods Sing f and ND. Relative version keeps
whole f^-1 C graph, proves full protected preimage equality and complement
homeos. No literature tameness-equivalence claim. Cannot use already-standard
S4 Schoenflies circularly on original unknown M.

Actual polynomial S2 immersion (x,y,xz,s yz), s!=0, unique transverse double
point and actual smooth ambient chart with exact full core axes. Selected disk
param only proved continuous. Actual pinched-disk circle SDR, actual child
singular disk adjunction killing whole old core map, FiniteKinkCoreTower Nat
recursion on compact2Dcores with terminalcircle SDR. Finite stages are NOT SC;
inclusions CLOSED, do not instantiate open SeqSystem.

Raw compact GlobalSelfPlumbing: disk radius3 minus open holes ±1 radius R=1/4,
times normal disk r=1/8, actual signed closed-cross local piece and actual ports.
Compact/T2 derived. Actual outer solidtorus marking and collar containing open
nbhd. Actual3piece global core disk/exact unique double fiber/outer zero-section
identity/range outsidezero unionlocalaxes. Actual global SDR fixing full core,
all-time signedport formulas. Space≃circle with actual old core markedcircle.
Real immersion parameter s and negative Bool independent, no orientation/frame
identification proved. GlobalPlumbingFilling gives actual ClosedCell2 disk with
boundary exact outerMark; actual adjunction along mark gives child filling.

Actual intrinsic OPEN InteriorSpace with FOUR genuine open real4 charts and
chartedSpaceInterior DEF on original topology, install letI. Actual H restricts
to interior SDR; actual open core quotient via compact quotient open-target
restriction, source/target homeos; actual interior≃circle inverse markedcircle.
No openDisk compactness or S1xR3/homebody recognition. TowerLimitConnectivity
actual open SeqSystem SC iff eventual finite-stage filling, not applied to2Dcores.

Previous six boundary modules: actual boundary complement quotient, sphere
normal seam open embedding, actual lateral Ioo×Phase² corner chart, actual
boundary loop from localradials+negativephasehalfturn+outside.reverse. Original
circleLoop closed embedding and exact intervalfiber only endpoints identified.
Explicit global circle coordinate theta=clamp((1-R-Re z)/(2(1-R))), zero on
ENTIRE local block and exact outsidebase formula. Coordinate itself hEq.
Boundary coordinate composite~circle negation, so actual BoundaryCircle→WHOLE
compact Space hEq with exact forward map; F∘actualBoundaryCircle null=>wholeFnull.
This does NOT identify entire boundary with a circle or construct a solidtorus.

## Next genuine geometry; do not refine completed SDR/flowboxes

Full transverse overlaps are now proved but can mix longitudinal and
transverse coordinates. They are not one map F from an open neighborhood of
circle×{0} in circle×R² with a periodic product coordinate and local injectivity.
Need actual periodic transverse map (or actual geometric alternate), then
uniform injectivity/radius and a real closed embedding S1×D2 into boundary,
core a PROVED actual generator, actual neighborhood and required zero framing.

Read research/periodic-boundary-tube-assembly-gap.md (61-line source/API study).
Two routes: directly solve transverse gluing/return for these explicit charts;
or build raw angular/seamCartesian smooth atlas (do NOT declare graph/abs maps
smooth), actually ambient-smooth finite curve corners with third-coordinate
cutoff and global support, then construct actual smooth normal bundle/frame
and varying-base tubular map. Existing smooth frame/solidtorus APIs require
real bundle/orientation data and do NOT embed a tube into N. Soul exponential
requires total convexity/completeness; compact-ambient exponential theorem
cannot be applied by pretending open N compact. General smooth-embedded-circle
tubular constructor not found in inspected APIs; a framed local inverse proof
or new construction is needed. Actual N may acquire its own smooth structure,
not the original problem's arbitrary M without proof.

Important scope choice: exact old polygonal circle as tube zero section was
OUR intermediate contract, not the user final theorem. An actual smoother
embedded generator is equally legitimate if actual ambient homotopy (including
proved degree±1 reparam) or actual q-coordinate calculation derives generator
status. No need to transport tube back solely for the old parametrization.
Do not change the original final theorem or assume generation as input.

After parent outgoing torus, attach actual child outerMark with collars and
manifold seams and construct next outgoing tori at all stages. Actual filling+
proved generation are available once geometry exists. Still missing compact
rounded manifold/regular-neighborhood recognition, finite one-handlebody normal
form/cancellation/graph ambient compression, true 4Dopen tower, absolute CH
compatible nested balls, relative CH standardness/design-gap quotient, and
placement/smoothing/recognition in ORIGINAL puncture M. No n>=5 theorem at4,
no missing standardness axiom/field or extra final premise. Original target absent.

Primary Freedman distinctions in research/casson-handle-core-entry.md.
Naive plumbing product framing differs from required zero framing pp376–377;
never identify them for free. Interior(CH) theorem does not give relative marked
standardness. PDF research/sources/freedman1982.pdf SHA
`e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`.
Goal ACTIVE with actual progress. No update_goal unless original completion
or genuinely repeated external/input blocking threshold is satisfied.
