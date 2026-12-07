STATUS: REDUCED (1 residual: Step3SelectedA7RawNeckProducerResidual5D)

## Decision 18 — pause checkpoint

The latest binding instruction supersedes the earlier instruction to work
without stopping while a residual remains: finish only the active theorem
and builds, then stop so the project can be resumed by another model. No
new residual or split was started for the pause. The lane remains REDUCED,
not CLOSED, and the mandatory nonempty-family witness is not waived.

**Exact remaining residual.**
`Step3SelectedA7RawNeckProducerResidual5D`, defined in
`Poincare4DModern/Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`.
It asks, from the Step 2 input, for an updated A' and chosen A7 geometric
duals G, and for each actual diagonal marking one
`Step3PreparedSmoothNeckWitness5D` on the **proved chosen thick collar**
and spin-corrected zero-control geometry. There is no all-scales premise:
the proper control and loop filling for every scale are already proved
from that fixed raw geometry. The exact downstream acceptance is
`Poincare4DModern.Accept.step3_closed (h : Step3SelectedA7RawNeckProducerResidual5D)
: BKKPR20Step3Obligation5D_preparedSmoothNecks`.
This is the only hypothesis of current acceptance.

**Closed links:** actual global thick Whitney collar production covering
all excess, complete middle-level loop filling and stable parallelizability/
spin, one fixed witness at every DET scale via proper coarsening, explicit
canonical regular Clifford L and prepared discs with LF carriers,
actual unique aligned partner hits and independent orientation adjustment,
actual compact pairwise-disjoint locally finite guide tubes and their
common orientation multipliers, full Euclidean blend regularity and exact
all-normal smooth overlap equations, and exact core algebra/LF transport.
All are separately compiled; details and declarations below.

**Open links (not disguised as new Props):** A' and selected regular
geometric duals (A7), locally finite *generic* G with transverse finite
disc/sphere/self crossings and exact opposite paired cancellation (FAB3),
actual chosen cap/guide normalization and smooth two-neck assembly
with all own-rest and foreign-neck collision clearances, final
family fields, and the full nonempty witness (A6). The guide/neck local
geometry is substantially proved but not yet assembled across all k.
Do not substitute arbitrary already-chosen G/L or assume embedded
partners. The regular G dual certificate is needed; the bare A7 package
does not state full bijective frame derivative.

**Single next step on resume:** complete the general-position and
successively-small locally finite paired partner construction on the
chosen regular A7 attaching duals, using the compiled offset alignment,
unique pole hits, independent orientation, and
`exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`.
First check whether FAB3 has delivered precisely this certificate.
It must preserve chosen pole hits/clearance and provide finite transverse
disc and inter-partner intersections and paired PP/NN/PN/self sums,
not merely invoke genericity. This is the remaining hardest global
neck-family link; the local concrete blend and guide construction can
consume its actual output. A7 and A6 handovers are separate prerequisites. Under decision 18a FAB3 continues unsupervised; check its outputs by the lead gate when work resumes, rather than treating its claims as proved. A6 stopped with compiled `_A6_PartnerAndCharts5D` (Module 3a), but Module 3b and Accept/A6b.lean absent. A7 was still running at 14:51Z; consult its HANDOVER and REPORT for final status. **Warning:** the disc interior is not contained in the thick collar; `I.disc_core_col` only applies for ‖u‖≥63/64. The FAB3 14:35 disjointness argument for the whole disc is invalid; actual finite transverse disc crossings and paired cancellation are needed (correction appended in INTERFACE_NOTES).

**Final serial validation:** `build_accept_pause_final.log`, exit 0,
3761 jobs. Exact kernel output:

```
'Poincare4DModern.Accept.step3_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3761 jobs).
```

Build command:
```sh
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.S3
```
Acceptance source SHA-256
`c30a1a60d57e92b4ca1b36faff0c472ffcccfa774464b7f93e01ef873c125e17`.
All three internal S3 helpers completed their current block and stopped.
No further build or new theorem is planned during the pause.

### Final in-flight blocks — all compiled

- `OrientedCanonicalPrepared5D`: `step3_liftedModelArchSigns_annular_omit`,
  `canonical_preparedNeckInput_of_discs_oriented` expose the actual opposite
  signed intersections in the original attaching sphere charts, using any
  omitted point outside the thick collar (the A7 dual hit supplies one).
  Exact model maps and actual disc data are retained. Build
  `build_orientedCanonicalPrepared2.log` (3765 jobs).
- `SmoothNeckCapCoordinateSigns5D`: `det_neckSouthStereoTransition`,
  `det_neckGnomonicToStereoN_zero`, `det_neckGnomonicToStereoS_zero`,
  `step3_capFrameCoord_det`, `step3_capFrameMap_det_transport`,
  `step3_capFrameMap_transverseSign_transport`. Exact cap coordinate
  derivatives have determinants −1/4, +1/4, −1/4 respectively; the exact
  normal reflections account for the four raw endpoint determinant signs.
  `build_neck_cap_signs3.log` (3784 jobs).
- `SmoothNeckEndpointPatches5D`: `exists_neckSouthStereo_patch`,
  `exists_neckGnomonic_patch` give fixed positive latitude neighborhoods
  mapping into the prescribed small cap coordinate ball and exact inverse
  reconstruction, independent of later δ. `build_neck_endpoint_patches4.log`
  (3664 jobs).
- `SmoothNeckDataFromGuides5D`: `exists_smoothNeckData_from_guides`,
  **constructs every field of one actual SmoothDoubleTubeNeckData**
  from two concrete regular guide charts and their normalized cap maps.
  Chooses a common δ cutoff first, then supports ANY sufficiently small
  positive ε (so δ·ε can be below the actual G/L normal narrowing bounds).
  The two exact global ψ maps are retained in the output together with
  injectivity on their raw cylinder and actual box bounds. This is not
  yet all the ambient cross/own-rest fields of the family. Build
  `build_neck_data_guides1.log` (3783 jobs).
  All these theorems have precisely the three standard axioms.

### IN PROGRESS, NOT COMPILED

The serial fresh-object audit of every S3-owned Step3 module leaves only
`BKKPR20_Step3_EuclideanNeckModel5D.lean` without an object, the inherited
**retired** draft. Last historical log `build_euclidean_final.log`: first
error at line 160 (type mismatch after simplification), then lines 361–372
(factor map type mismatch) and additional errors. Its entire intended
result is already supplied by compiled
`BKKPR20_Step3_A6_EuclideanNeckModel5D` and the exact concrete blend
modules; do not repair or import the retired file unless a new necessity
arises. No other active S3 draft lacks a fresh compiled object.
A6/A7 unclosed work belongs to their respective HANDOVER/REPORT, not to
a currently imported S3 source with errors. A6b remains absent.

**Uncompiled mathematical lifting, exact remaining local argument
(not a theorem yet):** For each k, use the actual fixed D1/D2 and
`D.exists_neck1/2_avoid_retained_G/L` to select cap radii a and δ cutoffs.
Take fixed old cap patches by `exists_neckSouthStereo_patch` and
`exists_neckGnomonic_patch`. For the first neck the compact forbidden
set consists of the old positive G-offset core outside its chosen
south patch, the old L core outside its north patch, and the entire
negative G-offset core; the second neck uses the analogous opposite
pieces. These sets are compact by continuity and closed latitude
conditions. The disjoint guide axis meets only its selected endpoints,
so shrink its box by `exists_step3GuideBox_clearance`, intersecting
with the already allowed clearance region. Choose δ below all the
cutoffs and then ε with δ·ε below every actual width bound.
For `hNeck_avoid_rest`, use `N.core_eq_neck1/2_extended` and the exact
`N.extMapRaw_eq_north/mid/south` formulas. A retained G/L parameter in
the fixed cap patch has explicit q with ‖q‖<a and exact coordinate
inverse; use the equality E(H q)=old retained core and E injectivity
with the raw Φ image in the guide box, then the compiled retained-cap
collision exclusion. Outside the patch the forbidden compact set
settles clearance. Opposite partner copy is wholly forbidden.
`hNecks_disj` follows from disjoint guide neighborhoods and narrow
boxes; `hNeck_i_inj` from source core injection and raw guide injection.
Finally use `SmoothDoubleTubeNeckData.disjoint_core_of_parts`,
`external_zone_of_parts` and
`smoothDoubleTube_partner_intersections_transport` for cross-index
family fields. This exact lifting remains to be written after resume;
it is not counted as a closed residual.

**Frozen hashes:** verified the four RULES files and all four decision-8
files unchanged, as well as MasterReductionV2. No edits to the frozen
definitions, vendor or synced sources. The old false neck contracts were
retired by decisions 6 and 8; the repaired smooth target survived the
hostile audit. No fourth failure established during this continuation.

Full declaration statements are in `STATEMENTS.md` (and source modules).
Detailed compiled evidence follows; prior residuals shown as historical
checkpoints were superseded by the one listed above.


## Continuation 4 / decision 9 (2026-12-05T13:06Z)

The lead answered YES to the ambient question: any concrete smooth 4-manifold
with the needed global geometry is acceptable. A6 owns full non-vacuity in
parallel; it remains mandatory before CLOSED but no longer blocks producer proofs.
The supervisor explicitly superseded the older continuation-3 draft by
CONTINUE4.md. Acceptance stays on the decision-8 smooth target; the current
task is the thick collar producer and smooth neck geometry.

### Last compiled guide orientation and intrinsic-frame links

- `GuideSheetTransverse5D`, `GuideSheetSigns5D`,
  `NeckGuideOrientedFamily5D`: `step3GuideSheet_transition`,
  `step3GuideSheet_transverse_iff`, `step3GuideSheet_sign_relation`,
  `step3Guide_horizontal_sign`, `step3Guide_horizontal_sameSign`,
  `step3GuideSheet_sign_factor_constant`, `step3GuideArc_endpoint_signs`,
  `exists_step3NeckGuideTubes_oriented`. The flattened guide sheet
  carries a common oriented sign multiplier at the two normalized
  endpoints; the actual cap transverse signs now imply the needed
  horizontal determinant compatibility. All actual guide family
  geometry, compact pairwise disjoint locally finite carriers,
  exact endpoint hits, and closed obstacle clearance are retained.
  `build_neckGuideOriented6.log`, 3768 jobs.
- `IntrinsicFrameSign5D`: `step3MapFrameSign_eq_transverse`,
  `step3MapFrameSign_eq_chart`, `step3MapFrameSign_ne_zero_iff`,
  `step3MapFrameSign_continuousAt`, `step3MapFrameSign_const`,
  `step3AnnularFrameSign_eq_det`, `step3AnnularFrameSign_const`.
  Intrinsic ambient framing sign of a regular annular frame is
  chart independent and constant for ALL sphere parameters and ALL
  normal parameters in the closed disc, including the disk boundary.
  The proof uses connectedness and correct oriented hemisphere
  transitions, not a discontinuous choice of preferred hemisphere.
  `build_intrinsicFrameSign3.log`, 3666 jobs.

All only `[propext, Classical.choice, Quot.sound]`.

### Continuation 4 — oriented endpoint and genuine offset hit geometry (14:45Z)

The following are **compiled actual mathematics**, with no new residuals:

- `ChartOrientation5D`: `exists_step3_maximalAtlas_of_regularChart`,
  `step3_manifoldTransverseSign_chart_pushforward`,
  `step3_oppositeTransverseSigns_chart_transport` retain the exact
  signed orientation multiplier of a smooth regular chart. It is constant
  along any connected subdomain. `build_chartOrientation1.log` (3748 jobs).
- `CanonicalLiftModelCertificate5D`: additive explicit canonical
  construction `liftThinSuperEllipsoidAnnular_modelCertificate_4d`,
  retaining the actual unrotated Euclidean Clifford model and both exact
  local arch-hit parametrizations. This is necessary for oriented signs;
  the older existential theorem erased the model certificate. No existing
  theorem was edited. `build_canonicalModelCertificate1.log` (3655 jobs).
- `EndpointSignConstancy5D`: `step3_derivativeDet_same_sign_of_preconnected`,
  `step3_liftedModelArchSigns`: oriented nonzero sign of a regular
  coordinate change is constant on connected sets; the two concrete lifted
  model crossings remain exactly opposite. `build_endpointSigns2.log` (3752).
- `EndpointDeterminants5D`: `step3_endpointSchur_det`,
  `step3_horizontal_transverse_det` show detJ = detP detQ and det of
  transverse pair in a flattened guide equals detP times the sheet
  coordinate determinant. `build_endpointDeterminants2.log` (3663).
- `ArchSignTransport5D`: `step3_sheetTransition_det_ne_zero`,
  `step3_oppositeSigns_sheetTransition` prove a common smooth sheet
  parameter transition with regular core preserves the opposite pair.
  `build_archSignTransport3.log` (3757).
- `ArchSignsOnAttachingSphere5D`: `step3_annularCoreChart_injective_deriv`,
  `step3_liftedModelArchSigns_annular` now gives opposite nonzero
  crossings in the **actual** oriented attaching-sphere charts, not only
  in the Euclidean model coordinates. Uses a connected arch segment,
  embeddedness, an omitted pole outside the thick collar, and exact
  sheet equality. `build_archSignsAttaching2.log` (3761).
- `SmoothOffsetHitGraph5D`, `OffsetReparam5D`, `AlignedPartner5D`:
  `exists_step3_offsetAlignedPartner_4d` straightens the small normal
  fibers of the actual regular G by a smooth normal-dependent sphere
  rotation (product of Householder reflections). Core pointwise and
  signed sphere orientation are preserved, exact frame range remains
  inside old, full derivative remains bijective, every offset hits the
  arch at the **same south pole parameter**. Each old fiber is merely
  orientation-preservingly reparametrized (a smooth isotopy).
  `build_alignedPartner8.log` (3663).
- `AlignedPartnerPoleHits5D`:
  `exists_step3_alignedPartner_poleHits_4d` uniformly shrinks further so
  south pole is the **only** arch hit for every permitted offset; pole
  point map injective, exact transverse sign retained, any fixed closed
  other obstacle avoided. `build_alignedPartnerPoleHits1.log` (3664).
- `PartnerOrientation5D`: `exists_step3_orientAlignedPartner_4d`
  independently chooses the core crossing sign and frame determinant
  sign at south zero; the two explicit reflection operations preserve
  core/framing ranges and full regularity. `step3FrameDet_reverseOrient`,
  `step3FrameDet_reflectNormal` exact determinant negation at any w,v.
  `build_partnerOrientation2.log` (3665).
- `GuideEndpointTwist5D`, `GuideTwistTransport5D`, `GuideNormalForm5D`:
  `exists_step3GuideEndpointTwist`, `step3GuideTube_applyTwist`,
  `exists_step3GuideEndpointNormalForm`. Compactly supported independent
  orientation-preserving rotations of the arch tangent plane at the
  endpoints, preserving the normal plane and the fixed endpoints,
  followed by the two allowed common sign reflections, make the real
  Schur form exactly the A6 positive triangular form whenever the
  two endpoint P signs and Q signs agree. Smaller thickening remains in
  the old guide clearance. `build_guideNormalForm2.log` (3756).
- `SmoothNeckEndpointChart5D`, `SmoothNeckCapFrameChart5D`:
  `exists_step3_endpointChart_pullback`, `step3_capFrameMap_regular`,
  actual endpoint H = inverse guide composed with actual smooth cap
  chart, regularity and full horizontal projection derivative bijective
  from actual transverse sheet geometry. `build_neck_cap_frame4.log`
  (3758).
- `SmoothNeckGuideBlend5D`, `SmoothNeckCapFrameMatches5D`:
  `D.exists_neckBlend_in_guide`, `D.exists_neckBlend_guide_flatStrips`,
  four exact all-normal cap matches. Actual Euclidean Φ transported
  into guide E remains regular and injective on source band, meets
  no original sheet; exact overlaps use Gpos=id, Lnorth=reflectV1,
  Lsouth=id, Gneg=reflectV1.trans reflectV0. This also settles exact
  orientation convention for the endpoint matches:
  choose oriented G crossing equal Lsouth, opposite Lnorth, and
  intrinsic ambient frame orientation G equal L. All four raw cap
  chart full determinants then have the same intrinsic sign (minus raw
  frame sign). `build_neck_cap_matches2.log` (3782).

All listed builds print exactly `[propext, Classical.choice, Quot.sound]`.
The final actual signed canonical prepared input, guide orientation
comparison, and one local full neck pair assembly are now in progress.
The adopted target and acceptance remain unchanged; no frozen edit.

**Lead decision 16** (14:26Z): external A7/A6 lanes pause only *after* their
current runs end. At 14:36Z A7 is still running, with actual regular
dual construction from clean Whitney discs, complement filling/Whitney
disc and thin collar modules compiled; Whitney family assembly active;
its own REPORT exactly lists remaining clean-double-point isotopy and
belt/att dual masters. At 14:30Z A6 has concrete S²×S² model and actual
prepared input compiled; full smooth nonvacuity module not yet compiled.
On stop, their claims transfer here (FAB3 for witness) under decision 16;
do not edit A-lane files. Neither prerequisite is waived.

### Continuation 4 — next compiled neck links (14:20Z)

- `SmoothNeckCapIsolation5D`:
  `NeckBlendData_A6.exists_lower_core_collision_strip` and the upper
  counterpart: an actual blend-core collision with the fixed endpoint
  surface forces the source into the associated exact flat strip.
  `build_neck_cap_isolation3.log` (3663 jobs).
- `SmoothNeckConcreteBlend5D`, `SmoothNeckRemovedCaps5D`:
  `exists_exact_neckBlendData`, `D.exists_concrete_blend_arbitrary_box`,
  `D.exists_lower_core_collision_cap` and upper, `D.exists_concrete_flatStrips`,
  `D.neck_source_mem_cyl`, `neckModelMapZ_core_radius`. These use the
  *actual* blend; the image bound can be chosen after the fixed cap chart
  and the exact core radius gives the excised-cap zone.
  `build_neck_concrete_strips1.log` (3681 jobs).
- `SmoothNeckRetainedCaps5D`: `D.exists_neck1/2_avoid_retained_G/L`
  exclude all own retained-cap collisions in the fixed local endpoint
  charts, without requiring global G injectivity.
  `build_neck_retained_caps1.log` (3682 jobs).
- `GuideEndpointGeometry5D`, `NeckGuideClearance5D`:
  `exists_step3CanonicalArchGuidePoints`,
  `Step3PreparedNeckInput5D.disc_core_avoid_originalSpheres`,
  `step3CanonicalL_only_hits`, `step3NeckGuide_hitSet_finite`,
  `exists_step3NeckGuideEndpointParams`,
  `exists_step3NeckGuideTubes_of_endpoints`: actual opposite L poles
  lie on the incident arches outside the small collars; for actual
  unique shifted G hits the finite forbidden endpoint sets, disjoint
  guide charts with normalized endpoints, and closed clearance from
  the discs, every other sheet and every non-cap part of L/G follow.
  `build_neckGuideClearance4.log` (3755 jobs).
- `DoubleTubeCrossTransport5D`:
  `SmoothDoubleTubeNeckData.disjoint_core_of_parts` and
  `SmoothDoubleTubeNeckData.external_zone_of_parts` prove full final
  core disjointness and target latitude-zone restrictions from the
  actual constituent core decomposition, not a premise about an
  already constructed family. `build_doubleTubeCrossTransport1.log`
  (3727 jobs).
- `EndpointSchur5D`: `step3_endpointSchur` and
  `step3_endpointSchur_triangular` prove the regular cap derivative
  splitting: invertibility of the transverse horizontal block and
  of the full map forces the residual normal-to-arch block invertible.
  Prescribing its oriented second direction as the guide axis gives
  exactly the triangular A6 normal form.
  `build_endpointSchur2.log` (3662 jobs).

Every successful build above prints only
`[propext, Classical.choice, Quot.sound]`. Remaining geometry is still
substantial: the actual regular G choice and generic paired shifts,
endpoint chart orientation/tangent compatibility and exact chart
assembly into the global family. FAB3 has been asked to own generic
perturbation (existing finite paired-shift theorem is compiled);
A7's regular finger-move choice and A6's full non-vacuity are still
external prerequisites. No frozen definitions changed.

### Continuation 4 — actual compiled collar producer progress

Acceptance was rebuilt unchanged: `build_accept_continuation4.log`,
3725 jobs, [propext, Classical.choice, Quot.sound].

The global collar proof is now split into *proved geometric links*, not
unproved residual packaging:

- `BKKPR20_Step3_CollarNeighborhoods5D.lean`: 
  `step3_locallyFinite_of_finite_incidence`,
  `step3_exists_compact_disjoint_neighborhoods`,
  `exists_step3WhitneyCircle_neighborhoods`, and
  `exists_step3OuterCollarAvoidingDuals_of_local_models`.
  For compact disjoint paired Whitney circles lying on the two incident
  spheres, finite incidence and the A7 local finiteness give compact
  pairwise-disjoint locally finite closures of open neighborhoods, avoiding
  all dual cores, diagonal marks and other original sheets. Given local
  thick models in those neighborhoods, the full A7 collar package follows.
  Build `build_collar_neighborhoods3.log` (3720 jobs).
- `BKKPR20_Step3_GuidedExcessArcs5D.lean` and
  `BKKPR20_Step3_PhysicalWhitneyCircles5D.lean`:
  `exists_step3_sphereArcStrips_4d` and
  `exists_step3_physicalWhitneyCircles_4d` produce actual arcs and
  pairwise disjoint compact Whitney circles from the finite signed
  excess partition and A7 package, including overlap only at the
  prescribed endpoints, clearance from all forbidden cores and diagonal
  marks, and coverage of every excess intersection.
  Build `build_physical_circles3.log`.
- `BKKPR20_Step3_ParabolicCompression5D.lean`:
  `exists_sheetPreserving_thickCollar_compress_4d` constructs an explicit
  smooth injective full-rank compression of the thick model's compact
  carrier into *any* thin parabolic lens neighborhood. It preserves exact
  membership in each sheet, covers the whole lens boundary from the outer
  collar and satisfies both transverse strip widths. Build
  `build_parabolicCompression4.log` (3652 jobs).
- `BKKPR20_Step3_ExactLensCapture5D.lean`:
  `exists_step3_exact_lensCapture` proves the necessary **reverse**
  sheet inclusion by shrinking the thin collar: the complements of the
  open strip patches in the two closed sheets are closed; their union
  misses the compact lens boundary; a thinner neighborhood excludes it.
  `BKKPR20_Step3_ThickLensComposition5D.lean`:
  `step3_thickCollar_of_compression` composes the compression and
  captured thin chart, obtains open embedding and nonsingular derivative,
  exact full sheet equalities and covers the whole Whitney circle.
  Build `build_exact_lens_composition2.log` (3653 jobs).
- Thin local annular strip chart and orientation transport **compiled**; the
  complete thick collar construction is given below.
- `BKKPR20_Step3_SmoothNeckCapCoordinates5D.lean` now **compiled**:
  `neckSouthStereo_scaled_smoothSouthCapDisk`,
  `neckPolarGnomonic_scaled_smoothNorthCapDiskL`,
  `neckPolarGnomonic_scaled_smoothSouthCapDiskL` give exact endpoint
  scaling equations for A6's cap chart data, eliminating the analytic
  approximation remainder for these coordinates. Build
  `build_cap_coordinates2.log` (3662 jobs).

### Closed mathematical link: all DET scales from ONE raw smooth witness

Four NEW modules compile:

- `BKKPR20_Step3_SmoothWitnessRecontrol5D.lean`:
  `SmoothOuterCollarSystem.recontrol_step3`,
  `Step3PreparedNeckInput5D.recontrol_step3`,
  `Step3PreparedSmoothNeckWitness5D.recontrol_step3` transport the
  identical smooth collar, disc, L, G, both ψ maps and all their
  algebraic data between two control functions and radii. Only diameter
  proofs and equality of the big obstacle set are needed.
- `BKKPR20_Step3_FixedSmoothWitnessAllScales5D.lean`:
  `exists_step3_fixedSmoothWitness_allScales` takes a single fixed
  spin-compatible collar C₀ contained in the raw collar images, its
  big system and the actual smooth neck witness W, and produces a
  `Step3ChosenScaleGeometry5D δ_det` with a witness for **every**
  δ_det. The compact carrier family is the disjoint-index union of
  raw F.K and each W disc/neck framing union; local finiteness of the
  latter is W.F.lf_family. Proper slow coarsening followed by rescaling
  simultaneously controls all these carriers and the actual whole-loop
  fillings. Both sphere/dual systems are rebuilt on the same collar,
  their big obstacle set is exactly fixed, and the recontrol theorem
  preserves all geometry and algebra. No independent choice of C for
  different scales is needed.
- `BKKPR20_Step3_FixedRawGeometry5D.lean`:
  `exists_step3_fixedRawGeometry` constructs a single actual
  spin-corrected raw collar and both sphere systems under zero control
  (not proper, and not passed to DET), with thick-image containment.
  `exists_step3_fixedRawPreparedInput` gives an actual regular disc
  and L on that chosen geometry; all loop fillings are proved using
  the middle-level theorem, with trivial diameter under zero control.
- `BKKPR20_Step3_FixedRawProducer5D.lean`:
  `Step3FixedRawProducerResidual5D` asks for only A', raw locally finite
  geometry F and **one** prepared smooth neck witness on the chosen
  zero-control geometry. It has no δ_det quantifier or proper-control
  data. `step3_prepared_smooth_obligation_of_fixedRawProducer` proves
  the exact adopted obligation, with no hidden extra assumptions.

This is a strictly smaller geometric residual than the original
all-scale producer: all control-scale construction for the actual
fixed witness is now proved even when the original slab radius has no
uniform bound on its final disc/dual carriers. No frozen statement
changed. The new acceptance, retargeted to the smaller residual and
built, is:

```lean
theorem Poincare4DModern.Accept.step3_closed
    (h : Poincare4DModern.Outer.Step3FixedRawProducerResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Outer.step3_prepared_smooth_obligation_of_fixedRawProducer h
```
`build_fixedraw_producer5.log` succeeded (3728 jobs);
`build_accept_fixedraw.log` succeeded (3729 jobs).
Exact output:
```
'Poincare4DModern.Accept.step3_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All newly exported theorem audits likewise list exactly the three
standard axioms. Full-witness non-vacuity remains A6's task. The
remaining raw neck construction will use the actual selected
geometry rather than reparametrizing unrelated arbitrary L/G data.

### CLOSED mathematical link: entire thick collar producer

`BKKPR20_Step3_AnnularGuidedStrips5D.lean` and
`BKKPR20_Step3_ThinCollarForPhysicalCircle5D.lean` prove
`exists_step3_thinCollar_on_annular_strips_4d` and
`thinCollarForPhysicalCircle`: the actual spherical strip frames are
regular, orientation-corrected, relative-open embeddings on the
respective core sheets; the Core parabolic collar chart maps the
whole boundary exactly onto the paired physical Whitney circle, and
has exact strip equations. Build `build_thin_collar6.log` (3744 jobs).

`BKKPR20_Step3_ThickCollarFromLens5D.lean`,
`exists_step3_thickCollar_of_thin_lens` combines capture, compression,
and composition (3655 jobs). Finally
`BKKPR20_Step3_OuterCollarProducer5D.lean` proves

```lean
theorem exists_step3_outerCollarAvoidingDuals_5d
    (A : BKKPR20Step2Data5D hU Wctrl orient)
    (G : Step3GeometricDualPackage_A7 A.belt A.att)
    (θ_S θ_T : A.ι → SphereS2) (p : A.ι → M)
    (hpS : ∀ i, (A.belt i).core (θ_S i) = p i)
    (hpT : ∀ i, (A.att (A.perm i)).core (θ_T i) = p i)
    (hdiag : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A.belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (A.att (A.perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    Nonempty (Step3OuterCollarAvoidingDuals_A7 A.perm p G)
```

with the same implicit manifold/cobordism parameters as A7. This covers
**all** excess crossing points for **every** prescribed positive
diagonal. Pairwise disjoint and locally finite open thick collars
have compact locally finite carriers; every carrier avoids diagonal
marks, nonincident sheets, and all geometric dual cores. No spread,
collar, or path existence hypothesis is used beyond A and G. It
therefore completely closes S3's thick-collar piece of A7's split.
Build `build_outerCollarProducer2.log` (3749 jobs), standard axioms.

Acceptance shrunk again; NEW `BKKPR20_Step3_SelectedA7RawNecks5D.lean`
defines `Step3SelectedA7RawNeckProducerResidual5D`: choose A' and the
actual geometric-dual package G once, then on the now-proved chosen
collar and raw geometry give one smooth neck witness. The collar and
all-scale requirements have been removed by compiled theorems. The
A7 output and neck output remain joint existentially so that we do
not impose a universal neck generator on an arbitrary G with possibly
singular derivatives. A7's actual regular dual output is needed for the
next split, not a new arbitrary-instance hypothesis.

Current acceptance:
```lean
theorem Poincare4DModern.Accept.step3_closed
    (h : Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Outer.step3_prepared_smooth_obligation_of_selectedA7Necks h
```
`build_selectedA7_raw1.log` succeeded (3760 jobs),
`build_accept_selectedA7_raw.log` succeeded (3761 jobs).
Exact axiom audit:
```
'Poincare4DModern.Accept.step3_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Further compiled raw-neck geometry (post collar closure)

- `BKKPR20_Step3_PreparedInputLocalFiniteness5D.lean`:
  `exists_step3_fixedRawPreparedInput_locallyFinite` prepares the
  actual disc family on the **same** chosen raw C and S_big using a
  proper intermediate constant DET radius, then recontrols it to zero.
  This preserves the LF full disc framing certificate. The key proof
  `step3_locallyFinite_of_proper_control_anchors` uses compact
  preimages of bounded radius intervals and the actual locally finite
  Whitney boundary anchors. Zero-control arbitrary disc choice would
  not guarantee LF. `build_prepared_input_lf2.log` (3728 jobs).
- `BKKPR20_Step3_PartnerDualClearance5D.lean`:
  `exists_step3_alignedPartnerDuals` aligns the actual A7 incident
  geometric duals to south pole with SO3 reparametrization and narrows
  normal fibers. With regular framed derivative of actual A7 duals as
  an explicit premise, it proves regular partner family, sole core hit
  at south pole, all retained frame normals avoid the original spheres,
  full frame avoids the CLOSED raw thick collar union (so no G/L or
  G/boundary intersections), and local finiteness by
  `Step3OuterCollarAvoidingDuals_A7.att_incidence_finite`.
  The latter holds even for the chosen collar package, by compact
  incident sphere and collar LF. This does **not** yet prove generic
  partner perturbation or paired pushoff transversality.
  `build_partner_clearance2.log` (3726 jobs).
- `BKKPR20_Step3_FinalNeckLocalFiniteness5D.lean`:
  compact LF original carriers admit enlarged compact LF neighborhoods
  for perturbation; `step3_smoothDoubleTube_final_framing_locallyFinite`
  follows from exact framing-range decomposition and guide carriers.
- `BKKPR20_Step3_CanonicalLift5D.lean`, `SmoothNeckPoleAlignment5D`,
  `CanonicalPrepared5D`:
  `canonical_preparedNeckInput_of_discs` preserves the actual selected
  disc family and supplies exact canonical L arch hit parameters, their
  chart positions at opposite radial points, no belt hit, equatorial disc
  hit and all original prepared fields.
  `adapt_canonicalPreparedNeckInput` aligns both hits to the two
  poles by a Mobius boost, performs the exact latitude stretch for any
  prescribed cap scale, and chooses narrow normal width so retained L
  avoids KW. All maps other than L are fixed.
  `build_canonicalPrepared5.log` (3659 jobs).
- `BKKPR20_Step3_SmoothNeckSourceBounds5D.lean` and
  `SmoothNeckExactBlend5D` prove `exists_euclidean_neck_exactBlend_4d`
  (3677 jobs), with actual A6 blend, exact flat endpoint strips and
  closed-normal-domain source regularity, core injectivity and axis
  avoidance for every sufficiently small common width. `SmoothNeckAmbientTransfer5D`
  transports derivative and local injection into the ambient manifold;
  `SmoothDoubleTubeNeckData.ofFlatStrips` in
  `SmoothNeckFlatStripAssembly5D` builds **every field of the actual
  local neck structure** from exact cap strips and regularity.
  `SmoothNeckCapInverse5D` proves inverse charts of the exact scaled
  caps; `SmoothNeckExtendedBand5D` gives neck core injectivity on the
  extended bands and adjacent overlap exclusions. Far cap exclusion
  still requires appropriate guide chart clearance and quantitative
  endpoint estimates; the actual global neck family not proved yet.
- `OpenRegionPointMoves5D`, `OpenRegionSphereStrips5D`,
  `GuideTube5D`, `GuideTubeFamily5D`:
  `exists_step3_sphereArcStrips_guideRegion_4d` proves finite disjoint
  smooth arcs in the true open complementary region of each arch
  sheet (not just punctures), using path-to-dual and finite point moves
  supported in the open region. `exists_step3GuideTubeFamily_4d` proves
  disjoint compact LF carriers and smooth full-rank ambient guide charts
  with exact flattened sheet and axis parameter. Build
  `build_guideTubeFamily6.log` (3748 jobs).
  `GuideBoxClearance5D` compact clearance and smooth global extension
  of actual guide chart on smaller closed box, 3748 jobs.
- `PartnerIntersectionTransport5D`,
  `DoubleTubeCoreDecomposition5D`:
  `smoothDoubleTube_partner_intersections_transport` proves final
  double tube/partner regular intersections and exact algebraic sum
  from the two original partner caps (assuming the actual L and necks
  miss target), using the compiled algebraic surgery theorem.
  `SmoothDoubleTubeNeckData.range_core_subset_step3` gives exact
  inclusion into L, **shifted partner cores**, and the two neck bands
  (not merely full G frame ranges). Build
  `build_partner_transport1.log` (3726 jobs).

Every listed module compiled with [propext, Classical.choice, Quot.sound].
Current remaining geometry: actual A7 regular dual producer; local frame
straightening so both small normal-offset hits remain at the same
parameter pole on the arch (not implied by arbitrary regular frame);
generic immersed parallel copies with finite transverse self/mutual and
disc intersections, signed cancellation; actual disjoint guide endpoints
for those shifts, exact ambient blending and all cap/neck clearances.
FAB3 has been requested to focus on regular generic perturbation and
parallel-pair cancellation, avoiding S3's already-running guide/cap work.
A6 retains mandatory full non-vacuity. The adopted consumer builds
nullhomotopic `CInfFramedSphere` duals as before, using the actual L
nullhomotopy plus opposite partner copies and loop fillings
(`smoothDoubleTube_to_cinfFramedSphere_4d`).

## Decision 8 (2026-12-05T12:32Z): adoption and non-vacuity

The lead adopted the smooth prepared target; the previous adoption
question is closed. `Accept/S3.lean` was immediately retargeted:
```lean
theorem Poincare4DModern.Accept.step3_closed
    (h : Poincare4DModern.Outer.Step3PreparedSmoothProducerResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Outer.step3_prepared_smooth_obligation_of_producer h
```
`build_accept_prepared_smooth_adopted.log`: 3725 jobs, success; exact audit
```
'Poincare4DModern.Accept.step3_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Decision 8 requires a concrete nonempty witness before further residual
proving. **There is a mathematical issue with a globally Euclidean
ambient for the FULL witness, distinct from a local Euclidean chart.**
For any nonempty χ, pairX and pairY imply ι₁ and ι₂ nonempty.
`Step3PreparedSmoothNeckWitness5D` is parametrized by
`S_big : AnnularSphereCollarDualSystem ... (ι₁ ⊕ ι₂) χ`. Each i
in that index has an embedded closed spherical core
(`sph_inj` and compactness), and a geometric dual sphere
(`dual_hit`, `dual_unique`, transverse chart). Its meridian bounds
the punctured dual sphere (`meridian`, `puncturedSphereCap_avoids_pole`).
This is impossible in globally Euc4 by Alexander duality: the
complement of an embedded S² in R⁴ has H₁ ≅ ℤ generated by a
meridian. Equivalently the unique transverse intersection of the
two closed spheres is nonzero mod 2 but their intersection pairing
in R⁴ is zero. The same obstruction applies to a nonempty actual
diagonal Step2 datum, not just new neck data. This does **not** refute
the adopted type for the real middle level, which is not Euclidean and
has nontrivial H₂. Work on standalone Euclidean local geometry can
proceed; the full witness must use a global ambient carrying geometric
duals, e.g. S²×S² or a connected sum of such, with the collar/neck charts
Euclidean. This ambient issue has been sent to the lead. Moreover for the canonical
L, even the standalone full smooth family in globally Euc4 would yield
a closed shifted G with a nonzero algebraic intersection against the
original arch sphere: the glued L cap + neck + removed G cap null
sphere forces the opposite signed sum in the removed G cap and the
retained G cap avoids the sheet. The local Euclidean test can validate
collar, disc, Clifford geometry and neck source model separately; it
cannot validate the global transverse-sphere witness on canonical L.

**Compiled local non-vacuity prerequisite:** NEW
`BKKPR20_Step3_Collar_NonVacuity5D.lean` supplies actual smoothly
embedded annular framed spheres `collarNvBelt` and `collarNvAtt`
whose global mixed intersections are exactly the two local crossings
`(±sqrt(1/2),1,0,0)` (`collarNvCross_eq`), explicit identity-chart
`collarNvSystem` with χ=ι₁=ι₂=Unit, and
`smoothOuterCollarSystem_euc4_nonvacuous`. The whole inner handle
is disjoint from both cores (`collarNv_inner_disjoint`). The mark
`collarNvP` is outside the chart, not claimed as a Step2 diagonal
(since that is impossible in Euclidean ambient). It uses constant zero
control for the local test only. Build `build_collarnonvacuity4.log`
3652 jobs, standard axioms. This is an actual nonempty collar
structure witness, not the full neck-family non-vacuity.

**Compiled local disc and Clifford-sphere witness:** NEW
`BKKPR20_Step3_DiscClifford_NonVacuity5D.lean`. `collarNvDisc` is
the actual embedded smooth framed inner disc for `collarNvSystem.b_int ()`,
not a dummy boundary: its map is `whitneyInnerParam`, its global smooth
extension is `whitneyInnerExt`, and it avoids both original sheet cores
and the whole original open collar obstacle. The explicit theorem
`whitneyDiscClifford_euc4_nonvacuous` constructs this disc and the
rotated thin superellipsoid L on the singleton collar; both framings
injective with everywhere bijective derivatives on their closed disk
domains, L inside the big collar, L's retained middle belt disjoint
from KW, L disjoint from the actual disc boundary, and exactly one
disc–L core intersection (L latitude 0). It uses the already proved
`whitneyInner_thinSuperEllipsoid_transverseSign_eq_one` model sign
lemma as geometric background; the new witness statement records the
unique core hit, not an additional signed-intersection field. This
does not construct G, the two neck maps, or the global S_big.
Build `build_discclifford_nonvacuity3.log`: 3656 jobs, success;
both exported declaration audits report [propext, Classical.choice,
Quot.sound]. No claim of full non-vacuity or closure.

**Compiled source-neck regularity:** NEW
`BKKPR20_Step3_NeckModelRegularity5D.lean`.
`neckFramedProfile_bijective_fderiv_zero` proves invertibility
of the central radial/height profile. Compactness gives one uniform
positive normal width (`exists_neckFramedProfile_regular_width`).
`neckModelMapZ_bijective_fderiv_of_profile` uses an explicit differentiable
left inverse, and `exists_neckModelMapZ_regular_width` proves a single
0 < ε ≤ 1/4 works on the complete closed-disk framed domains of both
necks centered ±1/2. `neckModelMapZ_core_injOn` proves the source core
is embedded for |w_z|<1. The proof is independent of the ambient neck
map and does not assume its derivative. All five audited declarations
depend only on the three standard axioms; 3668 jobs,
`neckmodel-regularity-build4.log`. This supplies the underlying neck
source regularity needed for the ambient blend.

The lead's helper A6 is now **CLOSED**, with a fresh compiled object
`BKKPR20_Step3_A6_EuclideanNeckModel5D.olean`, theorem
`exists_euclidean_neck_blend_4d_A6` and `Accept.a6_closed`.
It gives the smooth embedded ambient blend with endpoint cap
agreements and invertible derivative; see A6's REPORT. The remaining
bridge is to choose actual L/G cap coordinates, ambient guide arcs
and fit the blend into admissible charts; A6's theorem is not itself
a complete family. A6's replacement and our source regularity are
complementary, not duplicates.

**Global model route if lead permits:** A7 is building the underlying
hyperbolic factor sphere/dual model on S²×S². A7 has been asked to
expose compiled chart and factor framing data for reuse, not duplicate
it. In one product stereographic chart keep the belt plane x₁=1,x₂=0
and modify the attaching core (u,v) to (f(u,v),1+g(u,v),v,0),
where the compactly supported planar modification gives
g=1−2u², f=u across the collar and another simple zero of g at u=3
outside the collar. The three resulting intersections consist of one
distinguished diagonal and one excess pair; choose the signs by the
orientation of g at the crossings. Normal frame in the first two
coordinates can be taken perpendicular to (f_u,g_u), and the other
normal in x₃; use a narrow tubular extension over the compact patch.
This is a concrete mathematical construction plan, not compiled
geometry. Take G a parallel belt-type sphere at a remote second
factor point, with the two normal pushoffs meeting the attaching sheet
far away. Route the north and south L caps along the two disjoint
opposite-sign v-rays in the attaching sheet (u=0); these avoid all
three original intersections (v=0) and the collar except the designed
starting endpoints. A6 blend uses the double southern stereographic
coordinate on G's cap (Mobius shrink scales it by δ) and gnomonic
coordinates on L's cap (sphereLatStretch δ⁻¹ scales exactly by δ),
allowing exact cap agreement rather than a false seam derivative.
Verification of this whole model and all smooth family zones is still
missing. The genuine global producer and full non-vacuity remain open.
The source-agent cap-coordinate draft was unbuilt at the end of the previous continuation, but it is now compiled as noted above.

## Continuation 2: adopted target and intrinsic obstruction

Decision 6 was initially applied. The then-acceptance file contained only
the import, the following theorem and its axiom audit:

```lean
theorem Poincare4DModern.Accept.step3_closed
    (h : Poincare4DModern.Outer.Step3PreparedProducerResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedNecks :=
  Poincare4DModern.Outer.step3_prepared_obligation_of_producer h
```

Build: `lake build Poincare4DModern.Accept.S3` (shared prescribed PATH),
`build_accept_prepared_adopted.log`, 3719 jobs, success.
Exact audit:
```
'Poincare4DModern.Accept.step3_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
This is a reduction, not closure. All frozen definitions remain unchanged.

### Mathematical attack on the adopted prepared witness (one selected input)

**New theorem, compiled:** in `BKKPR20_Step3_CapSeamObstruction5D.lean`,
`DoubleTubedAnnularNeckData.false_of_regular_L_cap_seam` is a contradiction
for even one regular L and neck N. It uses no zero/large-normal
reparametrization and no universal builder. At normal vector zero, put
t = L's latitude, t₀ = 7/8, Q(t) the charted L-core meridian.
The two cap and neck equations impose Q(t)=P(r_C(t)) for t≥t₀
and Q(t)=P(r_N(t)) for t≤t₀ near the seam, where
`P(r)=chartAt ... (N.ψ₁ (r,0,0,1))` and
```
r_C(t)=sqrt(1-t²)/sqrt(15/64),   r_N(t)=3/4+16(t-1)².
r_C(7/8)=r_N(7/8)=1.
r_C'(7/8)=-56/15,               r_N'(7/8)=-4.
```
Both sides are differentiable. The derivatives of Q on the two closed
half-intervals must coincide. Hence P'(1)=0 and Q'(t₀)=0.
The sphere local meridian in stereographic coordinates has a nonzero
derivative, and `L_bij` is an invertible full framed derivative, so this
is impossible. This argument is formalized via exact one-sided
`HasDerivWithinAt`, uniqueness of derivative, and `L_bij`.
The exported corollary is
```lean
theorem Step3PreparedNeckWitness5D.isEmpty_excess
    (W : Step3PreparedNeckWitness5D orient C S_big) : IsEmpty χ
```
with implicit parameters as in its actual file. Both theorems built
successfully (3655 jobs, `capseam-build3.log`), and both have precisely
the three standard axioms. The exact full-obligation consequence in the new
`BKKPR20_Step3_PreparedSeamConsequence5D.lean` is now compiled:
```lean
theorem step3_prepared_iff_controlled_geometry_empty :
    BKKPR20Step3Obligation5D_preparedNecks ↔
      Step3ControlledGeometryObligation5D IsEmpty

theorem step3_prepared_iff_frozen :
    BKKPR20Step3Obligation5D_preparedNecks ↔ BKKPR20Step3Obligation5D
```
The reverse direction obtains the genuine prepared input and builds the
empty family; no vacuous antecedent is used. Thus even selecting ONE
input cannot cure the old neck model. This is a defect at every scale, including the constant
radius 1. It is not a proof of the negation of the entire existential
obligation: the latter can still hold if geometric cancellation can be
performed first, contrary to the intended intermediate Step 3.

### Audit of remaining clauses

* Old all-normal `agree_north_bot/top`, `agree_south_bot/top` (quantified
  over every normal in Euc 2): the earlier cutoff counterexample showed
  those clauses fail on arbitrary input extensions. On a particular
  chosen input, that off-disk coincidence argument alone does not force a
  contradiction. The central-meridian seam theorem now does, without
  relying on any off-disk vector. The repaired model limits agreement to
  `‖v‖ < 3/2` (with `ε≤1/4`); the squash fixes the entire closed unit
  disk and a neighborhood thereof. North/south overlap domains use
  different flat heights; the previous large-normal collision no longer
  applies.
* Old `reverseOrientZ` reverses sphere latitude while leaving normal
  coordinates alone, inconsistently reversing ambient frame orientation
  on the negative cap relative to the other cap for a full-rank glued
  framing. The compiled `reverseOrientZ4D` simultaneously reverses one
  normal, preserving full framing orientation and reversing the core
  intersection signs. The existing smooth cap parametrizations match
  seam derivatives exactly (`smoothNorthCapDiskL_eq_doubleBeltMid`,
  `smoothSouthCapDisk_eq_doubleCapNorth`, `smoothSouthCapDiskL_eq_doubleBeltMid`,
  `reflectZ_smoothSouthCapDisk_eq_doubleCapSouth`).
* Obstacle/zone clauses: full old G framing avoidance of `C.K_W` is also
  inappropriate for the canonical L from the actual Clifford producer.
  A cap of L, the neck annulus, and removed G cap give a closed sphere
  mapped by the same global ψ from Euc4, hence nullhomotopic. The
  canonical L has one transverse hit with the arch sheet in each polar
  cap (opposite signs, `thinSuperEllipsoidArchPosPt_core_eq`,
  `thinSuperEllipsoidArchNegPt_core_eq` in the Clifford producer).
  If G and neck wholly avoid that closed original sphere, the glued
  cap sphere has just one transverse hit, impossible by intersection
  pairing. This is an additional geometric reason specific to the
  canonical L (not claimed as an additional universal Lean obstruction).
  G should be allowed to meet the original sphere in its removed cap.
  Require avoidance on the retained cap framing instead; keep neck
  avoidance for both sheets and all closed-disk normals and maintain
  boundary-framing disjointness. The book uses immersed parallel copies,
  not necessarily mutually disjoint embedded G's (BKKPR pp. 285–287).
* Disc–neck, disc–G, L–neck, L–G, other dual–neck, other dual–L,
  other dual–G zones: all refer to the retained-piece ranges or rule out
  intersections with excised caps. They are compatible with the intended
  disjoint guided tubes, a dual pole away from Whitney collars and
  transverse pushoffs, **provided** the actual construction proves
  them, including finiteness, transversality and the stated cancellation
  sums. Self-zone conditions permit immersed PP/NN/PN intersections
  only on retained caps, with their combined signed sum zero. This is
  materially weaker than forcing three pairwise disjoint embedded
  pieces. No proof that these conditions are achieved at nonempty χ is
  being claimed.
* All scales vs fixed A': for fixed A', raw collars, sphere/dual and final
  disc+neck compact locally finite carriers, choose r anew per δ_det;
  `exists_slow_coarsening_for_locallyFinite_compact_family` and
  `exists_proper_controlRescaling_for_step3` give arbitrarily small
  control diameter on every member, while preserving the all-loop
  two-radius estimate. No intrinsic conflict between one A' and all
  scales. The current scale producer controls the carriers in F.K; the
  neck producer must arrange its whole final frame inside such carriers
  or explicitly prove `D_small` at every scale. Local finiteness of the
  resulting family is a genuine additional requirement; it does not
  follow solely from compactness of individual spheres. Changing r does
  not transfer A' back into the original Wctrl slab bounds; that
  reindexing must be handled by the finger-move producer.
* The original all-loop clause for ALL continuous middle-level loops,
  including its strict minimum of two chain radii evaluated at G(u),
  is already *proved* (`exists_middleLevel_const_loop_filling_5d` plus
  rescaling). No residual there.

## New repaired contract (NEW names; built and adopted by decision 8)

`SmoothDoubleTubedCliffordNeckFamily` and
`buildSmoothDoubleTubedCliffordDuals_4d` are now compiled in
`BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean` (3656 jobs,
`build_smooth_doubleTube_family1.log`). Use the previously compiled
`SmoothDoubleTubeNeckData` in lieu of old annular model. G is allowed
to be immersed and to meet the sheets on removed caps; add
`gPos_retained_disj_KW`, `gNeg_retained_disj_KW` and prove the final
self-cancellation using the already compiled
`smoothDoubleTube_immersed_self_intersection_zero_4d`. The new builder
has the SAME exact output as the old builder (disc–dual diagonal/off,
dual–dual/self zero, finite regular transverse framed duals, control and
local finiteness). It is a conditional construction, not proof of the
input geometry.

New adopted selected witness `Step3PreparedSmoothNeckWitness5D` has
the unchanged produced `I : Step3PreparedNeckInput5D orient C S_big`
and `F : SmoothDoubleTubedCliffordNeckFamily orient C I.discCInf I.L`.
Candidate `BKKPR20Step3Obligation5D_preparedSmoothNecks` changes only this
witness head in the adopted obligation. Current residual
`Step3PreparedSmoothProducerResidual5D`. The exact compiled reduction is
```lean
theorem step3_prepared_smooth_obligation_of_producer
    (h : Step3PreparedSmoothProducerResidual5D) :
    BKKPR20Step3Obligation5D_preparedSmoothNecks
```

The corrected annular consumer
`exists_annularGeomData_of_step2_collars_and_prepared_smooth_necks_4d`
and the full V2 bottom-preserving product and public product theorems
are compiled. The latter has the exact signature (with the same
implicit manifold/end parameters as the decision-6 public theorem):
```lean
theorem cappedCylinder_product_of_active_BKKPR20_preparedSmoothNecks_pipeline_v2_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedSmoothNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```
The new single-target build succeeded (3770 jobs,
`build_prepared_smooth_pipeline1.log`), with exact three-standard-axiom
audits on the smooth builder, annular consumer, full-obligation
equivalences, corrected reduction and both final product theorems. The
new candidate was adopted in decision 8; definitions are now frozen.

### Additional proved N4 transport prerequisite

`BKKPR20Step2Data5D.isotopyUpperHalfSlabControl` is compiled in
`BKKPR20_Step3_IsotopySlabControl5D.lean`: given a global middle-level
isotopy F and a natural bound L on the Wctrl displacement of
`upperCollarTwistHomeo A.R.U_bot F.symm` on the entire upper half, it
returns the exact `Regular23SlabControl5D` of the reindexed isotoped
cobordism, with K' = K + 2L. Lower controls unchanged, upper 3-handle
charts incur one L, and top collar comparisons incur two L by triangle
inequality. This is the actual slab transport lemma, **not** a proof of
uniform displacement or of the finger moves. Build
`build_isotopyslab2.log` 3704 jobs, three standard axioms. A7 can use
this prerequisite without duplicating it. A7 has landed its
`Step3GeometricDualPackage_A7` and
`Step3GeometricDualPackage_A7.toLocallyFiniteGeometry` interface
and is proving the N4 producer; no claim of A7 closure.

## Dependency chain (proved/missing, current)

| Link from Step 2 data | Status and declaration |
|---|---|
| actual stable framing of the middle level (N6) | PROVED `isSmoothStablyParallelizable4D_regularLevel_cappedCylinder`; actual spin correction `exists_spinCompatible_outerCollarSystem_4d` |
| pre/post-isotopy Step2 data A' with controlled global locally finite finger moves, unique transverse geometric duals (N4) | MISSING; per **decision 7** helper A7 owns `Step3FingerMoveProducer_A7`; local `FingerMoveDuals5D`, `FingerMoveDualsPart2_5D`, `HalfComplementLoopFilling5D` compile, but continuous half-complement discs alone do not realize global immersed framed discs/isotopy tracks |
| choose any prescribed positive diagonal; enumerate opposite-sign excess pairs with injective tagged endpoints and finite incidence | PROVED `extract_excess_pairs_of_kronecker_delta_at_given_diagonal_4d`, new `exists_excess_partition_finite_incidence_4d` (both sphere sides) |
| thick Whitney collars on all excess pairs, avoid diagonal/other sheets/dual poles and compact locally finite cover | PROVED `exists_step3_outerCollarAvoidingDuals_5d`. Historically: Compiled Core `exists_pairwiseDisjoint_arcs_in_sphereS2`, `exists_whitney_circle_collar_chart_4d` produce finite arcs and thin parabola-lens chart. New `exists_excess_partition_finite_incidence_4d` proves the incident pairing with tagged injective endpoints and finite incident pairs; still need dual-pole/obstacle avoidance and explicit sheet-preserving embedding of the full OuterThickOpen model into a thin lens neighborhood, plus locally finite family. `exists_smoothOuterCollar_of_guided_arc_4d` only supplies an open embedding, does not prove desired sheet equalities |
| compact locally finite carriers -> coarsening, both collar systems and bounds, exact identifications and spin, every scale | PROVED `step3_controlled_geometry_of_locallyFinite`, `exists_chosenScaleGeometry_of_locallyFinite`, `Step3UnscaledGeometry5D.assemble` |
| all continuous loop fillings, two-radius bound | PROVED `exists_middleLevel_const_loop_filling_5d`, `exists_rescaled_middleLevel_loop_filling_for_step3_5d`, integrated by `exists_chosenScaleGeometry_of_locallyFinite` |
| actual framed regular discs, L and H_L with avoidance/control/diagonal/off-diagonal (not neck) | PROVED `exists_preparedNeckInput_4d`, `step3ChosenScaleGeometry_preparedInput` |
| construct smooth double-tube neck on one prepared input at every scale | MISSING; original selected contract has compiled cap seam obstruction. Corrected model algebra/gluing/self/nullhomotopy proved, corrected family consumer compiled; geometric producer remains |
| repaired witness -> unchanged Step34 annular geom consumer -> DET -> product | PROVED `exists_annularGeomData_of_step2_collars_and_prepared_smooth_necks_4d`, `cappedCylinder_product_of_active_BKKPR20_preparedSmoothNecks_pipeline_v2_5d`; new target adopted in decision 8 |
| Euclidean neck model | PROVED replacement `exists_euclidean_neck_blend_4d_A6` (helper A6 CLOSED); source-neck regularity `exists_neckModelMapZ_regular_width`, `neckModelMapZ_core_injOn` compiled independently. Original old model module remains untouched. Actual ambient neck attachment remains MISSING |

## Prior wave and continuation 1 (compiled, retained)

The original frozen universal neck and first regular builder were both
proved equivalent to the stronger controlled geometry with empty excess:
`step3_frozen_iff_controlled_geometry_empty`,
`step3_regular_iff_controlled_geometry_empty`, `step3_regular_iff_frozen`.
The former used singular normal reparametrization; the latter preserved
all regularity on the closed disk by an off-disk cutoff and contradicted
the all-normal agreements + L_gPos_zone. Exact statements, proof paths
and axiom audits retained in [STATEMENTS.md](STATEMENTS.md) and
`build_accept_regular_offdisk2.log`, `build_off_disk_collision2.log`,
`build_off_disk_cutoff1.log`. Decision 6 retired both old targets and
adopted prepared; the current obstruction is different and intrinsic.

The retired decision-6 V2 consumer `cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d`
was compiled in `build_active_bridge_v2.log` (3761 jobs) and passes Step
1B's actual shell paths and Wctrl to Step 2, retaining the exact DET
statement and conclusion. Prior four-unbuilt-file state: three compiled
(MiddleLevelParallelizable, SmoothDoubleTubeNullhomotopy,
ImmersedPushoffAndArc) and the old EuclideanNeckModel still unbuilt; A6 has now proved its replacement.

## Substantive compiled collar prerequisite

NEW `BKKPR20_Step3_ExcessPairPartition5D.lean`: theorem
`exists_excess_partition_finite_incidence_4d` takes an actual Step2
datum A and an arbitrary prescribed positive diagonal. It pairs all
remaining signed crossings with **tagged injectivity on both incident
sphere parameter spaces**, avoidance of every selected diagonal
parameter, and **finite incident index fibers** proved by compactness
and local finiteness of the other sphere family. These are the precise
missing input facts to the existing finite disjoint-arc construction;
the thick collar itself is not proved. Two preimage uniqueness lemmas
and this theorem compile with standard axioms (3672 jobs,
`build_excesspartition2.log`).

## Build / axiom evidence and current file scope

All commands use the stipulated PATH and single-target builds, one
active S3 build at a time. In addition to acceptance above:

- `lake build Poincare4DModern.Outer.BKKPR20_Step3_CapSeamObstruction5D`:
  success retry 3, 3655 jobs, `capseam-build3.log`.
- `lake build Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeFamily5D`:
  success first try, 3656 jobs, `build_smooth_doubleTube_family1.log`.
- `lake build Poincare4DModern.Outer.BKKPR20_Step3_IsotopySlabControl5D`:
  success retry 2, 3704 jobs, `build_isotopyslab2.log`.
- `lake build Poincare4DModern.Outer.BKKPR20_Step3_PreparedSmoothPipelineV2_5D`:
  success first try, 3770 jobs, `build_prepared_smooth_pipeline1.log`.

The following are the exact reported axiom sets (line wrapping removed):
```
'Poincare4DModern.Outer.DoubleTubedAnnularNeckData.false_of_regular_L_cap_seam' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.Step3PreparedNeckWitness5D.isEmpty_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.step3_prepared_iff_controlled_geometry_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.step3_prepared_iff_frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.buildSmoothDoubleTubedCliffordDuals_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.exists_annularGeomData_of_step2_collars_and_prepared_smooth_necks_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.step3_prepared_smooth_obligation_of_producer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.exists_cappedCylinder_product_preserving_bottom_preparedSmoothNecks_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.cappedCylinder_product_of_active_BKKPR20_preparedSmoothNecks_pipeline_v2_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.BKKPR20Step2Data5D.isotopyUpperHalfSlabControl' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Continuation 2 Lean files (all NEW except retargeted acceptance):

- `Outer/BKKPR20_Step3_CapSeamObstruction5D.lean`
- `Outer/BKKPR20_Step3_PreparedSeamConsequence5D.lean`
- `Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean`
- `Outer/BKKPR20_Step3_PreparedSmoothNeckWitness5D.lean`
- `Outer/BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean`
- `Outer/BKKPR20_Step3_PreparedSmoothPipelineV2_5D.lean`
- `Outer/BKKPR20_Step3_IsotopySlabControl5D.lean`
- `Outer/BKKPR20_Step3_ExcessPairPartition5D.lean`
- `Outer/BKKPR20_Step3_Collar_NonVacuity5D.lean`
- `Outer/BKKPR20_Step3_DiscClifford_NonVacuity5D.lean`
- `Outer/BKKPR20_Step3_NeckModelRegularity5D.lean`
- `Accept/S3.lean`

Additional decision-8 and local-geometry builds:
- `lake build Poincare4DModern.Accept.S3`: success, 3725 jobs,
  `build_accept_prepared_smooth_adopted.log`.
- `lake build Poincare4DModern.Outer.BKKPR20_Step3_ExcessPairPartition5D`:
  success, 3672 jobs, `build_excesspartition2.log`.
- `lake build Poincare4DModern.Outer.BKKPR20_Step3_Collar_NonVacuity5D`:
  success, 3652 jobs, `build_collarnonvacuity4.log`.
- `lake build Poincare4DModern.Outer.BKKPR20_Step3_DiscClifford_NonVacuity5D`:
  success, 3656 jobs, `build_discclifford_nonvacuity3.log`.
- `lake build Poincare4DModern.Outer.BKKPR20_Step3_NeckModelRegularity5D`:
  success, 3668 jobs, `neckmodel-regularity-build4.log`.
All exported audits in successful logs are exactly the three standard axioms.

Full statements of exported new results are recorded in [STATEMENTS.md](STATEMENTS.md).
Verified SHA-256 checks on all decision-6 frozen files:
```
e184ae98bf7e313fedd392c78cc12d1cd2ddf55a47b703241f4c58b03582d524  BKKPR20_ActiveEndToEndBridgeV2_5D.lean
0b3039ae93d5e7be1b49610ffb8a2ce2a9cfaa4cfb03c9ef3da6d77d279c155b  BKKPR20_Step3_PreparedGeometryResidual5D.lean
1f99e282a6c809f6d427ef5e5f0f84891398674bbac22524ad41b03081b5f8a3  BKKPR20_Step2_ObligationV2_5D.lean
6c524fc057426fb2f1b37b137a0994e62a240aea621b0071f63c814ca907495e  BKKPR20_Step1_W2ObligationV2_5D.lean
b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498  BKKPR20_ActiveEndToEndBridge5D.lean
```

Verified decision-8 newly frozen source hashes unchanged:
```
114f8f1d14798b5ff1259442aa039ad752839e9d2a3a4e417523a249ca53bd2d  BKKPR20_Step3_PreparedSmoothPipelineV2_5D.lean
a4b444f74840f2738ac0bbec7d3d104004e9cb15891a3e649fdf9104eac4d291  BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean
5a27efd69b5e72b83927737ef8e21d7d6b903a3b30feddc097299dd8d7b2fc5c  BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean
00d625e258dce9250c743cda0523803fc8bb334c377a5793de47a41a9e86857e  BKKPR20_Step3_PreparedSmoothNeckWitness5D.lean
```
