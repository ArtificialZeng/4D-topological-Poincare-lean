# LEAD-CX-ROW3-R2 geometry plan

## Frozen objects and ambient charts

Use `Poincare4D.Thm51Rows34.R2.Row3Geometry` verbatim. The containing space is `PlacementContractR3.Handle T`, through `complementAmbient`. Its inclusion sends a complement point to its two underlying subtype values. The ambient regular locus must contain every core and torus image because the source regular loci are required to be `univ`.

The intended local ambient charts are the root block's product coordinates away from plumbing, and the `KinkyPlumbing.closedPlumbingHomeomorph` coordinates at each plumbing patch, transported through the actual node-block inclusions. At attachment seams one needs a compatible open chart across both blocks. Positive real transition determinants and smooth transitions must be proved for these actual maps. No such chart system has yet been supplied by the imported intersection definitions.

## Extended cores

For `a : PortIndex T 1`, start with the actual third-stage map `FiniteKinkCore.coreDisk` at `(T.children 1).symm a`. Attach the particular depth-one cylinder `connecting (SpinesR3Assembly.finiteSpines T 2) 1 a`. A candidate plane parametrization uses a rescaled closed unit disk on radius at most one and the connecting cylinder on the outside, with circle coordinate the radial direction and cylinder time tending to zero at infinity. At radius one its time is one. The common rim must agree through the actual attaching relation. The time-zero end lies on the deleted lower spine.

Before choosing a smooth radial profile, check the literal cylinder track and all identifications. Establish exact image equality with `extendedCoreSet T a`, absence of extra deleted points in the proposed parameter domain, and properness into `Complement T`. Closure in the root handle alone does not establish properness into that complement. A compact subset of the complement must have a uniform positive separation in cylinder time from the deleted end. Then verify source charts with full regular locus, smoothness, injective rank-two differential and a path to the chosen base point.

## Torus and the single intersection

Use exactly `distinguishedTorus T 2 1 one_le_two a.1 a.2`, lifted with the transferred `r2_torusOffTarget_holds`. Its local expression is `torusPatch`, obtained from the literal plumbing homeomorphism and `torusAmbient`. Use oriented circle-product charts on its source, with full regular locus.

PROOF_DAG A5 points to `TorusCommutatorTarget.facePuncture`, `faceBPoint`, and the crossing computation in `TorusCommutator`. Locate the actual equations and combine them with `R34Transfer.connecting_track`, transported by `r2_spines_eq`. Prove existence and uniqueness of both sheet parameters, then calculate the real four-dimensional determinant in one common oriented ambient chart. The other-core field additionally requires disjointness for every distinct port, including ports on the same parent block.

## Stop condition and verification

If a literal field is contradicted by the actual maps, stop construction of `Row3Geometry` and compile the obstruction in a probe before promoting it to an owned theorem. If the required charts or parametrization cannot be constructed within this run, record the precise missing obligation without asserting an obstruction. Every supplied theorem receives a throwing safety and constant-closure audit. The compression bridge and algebraic-dual target are outside this run. The original Poincare theorem remains incomplete.

## Result of this run

`R3v2GeometryTopology` supplies the exact torus lift, compact core-plus-cylinder support and closed extended-core carrier in the complement. `R3v2GeometryCharts` supplies a concrete oriented root-handle atlas on the product interior. Its regular locus is characterized by strict inequalities for both disk radii.

The actual block and cap inclusions use the marked topological homeomorphism `ArbitraryFinite.finitePair`. Its continuity gives no derivative identity in the supplied product coordinates. A compatible atlas across these actual seams and a plane parametrization of the precise support are still needed. Core parametrization, properness, full regular immersion, the transverse-single determinant and other-core avoidance are unresolved. No contradiction of a frozen field has been established.
