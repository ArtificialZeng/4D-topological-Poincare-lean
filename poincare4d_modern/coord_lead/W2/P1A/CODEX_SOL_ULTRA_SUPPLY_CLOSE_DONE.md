# CODEX_SOL_ULTRA_SUPPLY_CLOSE — verification and residual obligation

**Status: PARTIAL — unconditional closure NOT established.** This is a progress
and obstruction record, not a root-ready receipt. The target declarations
`cdxSolUltra_enriched_v3b_supply_uncond` and
`cdxSolUltra_hP1A_v3_uncond` have not been proved. No frozen source or sibling
source was edited by this lane, and no Core module written here imports Final.

## Certified advances

All names below are in namespace `Poincare4DModern.Core`. The new source
modules use the requested exclusive prefix
`BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_`.

### 01_ActualCrossingToRealWallPatch4D

Lean build exit 0 (4854 jobs, target about 10 s); no target-module warnings.

- `cdxSolUltra_common_ambient_push_preserves_selected_hit`
- `cdxSolUltra_self_hit_outside_one_sheet_ambient_support`
- `cdxSolUltra_no_actual_self_hit_clear_by_one_sheet_ambient_push`
- `cdxSolUltra_source_real_wall_patches_of_compatible_diffeos`

Every listed declaration's Lean output: `[propext, Classical.choice, Quot.sound]`.

Source SHA-256: `6620b46090fc2c66dffdb47f7ec16ff0bf2bbe244471b0ee4106b615fe1b5211`.

Compiled .olean SHA-256: `a54cadfb67c0424110afb8218f6a3596a93859c0ab428fb6300c61b81e6353f0`.

The first three declarations rigorously isolate the failure of the single
ambient-support self-hit strategy. A genuine selected self-hit has equal
images at two parameter points. If the retained point lies outside the
selected ball, source localization of the ambient support forces the common
image to be outside that support. The ambient map fixes it. At positive
radius this contradicts the requested crossing-clearing inequality at the
selected center. This does NOT refute source-local surgery or the supply
proposition itself.

The fourth declaration uses the compiled `cdxAstraV3B_simultaneous_source_patches`
to patch disjoint **source** balls. It produces an actual regular cap, exactly
the real-wall formula on the smaller balls, exterior full-disc clearance,
full-disc fiber equivalence, and preservation of the half-radius outer collar.
It is conditional on compatible local diffeomorphisms, exact chart equality,
the extended-map annular agreement, and full-width transition and exterior
clearance. It does not construct these local diffeomorphisms.

### 02_SpliceRimsTo02F1AndTopCaps4D

Lean build exit 0 (4851 jobs, target 9.1 s); no target-module warnings.

- `cdxSolUltra_fixedSelection_two_donors_with_exterior_tubes`
- `cdxSolUltra_receivingAnnulus_fullWallClear`
- `cdxSolUltra_assignedExteriorTube_controlled`
- `cdxSolUltra_fullDonor_controlledEnvelope`
- `cdxSolUltra_actualDonors_multiPartner_bodyRoom`

Every listed declaration's Lean output: `[propext, Classical.choice, Quot.sound]`.

Source SHA-256: `f89bb811b35843330854416b41e722fa163b7f344503623690c3266861dca1d0`.

Compiled .olean SHA-256: `1d303df072953a5446f16578c085d76ffc8a3283c343a5cd54acc75c005ecdf5`.

These declarations prepare two donor families and assigned exterior tubes
without changing the given `S1, sep, G, Sel`. They give full B-wall clearance
for donor receiving annuli (with complete framed receiving-rim identities),
full wall clearance and loop-fill diameter control for exterior tubes
(with core-circle endpoint identities), and body-radius room control for
finite collections of actual partners and donor envelopes. The two types
of endpoint identity remain distinct; this module does not create the
flank-to-exterior-tube framed seam or the final top-cap family.

### 03_CloseEnrichedV3BSupplyToHP1A_4D

Lean build exit 0 (4866 jobs, target 8 s); no target-module warnings.

- `cdxSolUltra_exit_of_convexRealPatches`
- `cdxSolUltra_stagePaths_of_convexRealPatches`
- `cdxSolUltra_enriched_v3b_supply_of_convexRealPatchSupply`
- `cdxSolUltra_hP1A_v3_of_convexRealPatchSupply`

Every listed declaration's Lean output: `[propext, Classical.choice, Quot.sound]`.

Source SHA-256: `10f02e334ecef8988555be664abf6012453fb14b5b039c14cc2c486cfa0c6942`.

Compiled .olean SHA-256: `136286ba9e01089d029e33f1e4a71de11d91ba97cd977e099928176f5a0541ae`.

New certificate `CdxSolUltraConvexRealPatches Qv st` gives a finite family of
isolated patch rooms on the actual Stage-2 base, with exact real-chart equality
across the full closed normal disc, full-width exterior and torus clearance,
and convexity of each projected bad footprint. For each clear point in an
inner support ball, the compiled convex ray-exit lemma applied at radius
`(d+D)/2` produces an exit through the larger room; this also handles `d = 0`.
Inside the support, the exact signed-wall membership theorem certifies the
path; outside the support, room separation and the exterior-clear hypothesis
certify it. Thus the separate `hExit` premise of SwCaseAAlt_05 is discharged
given the certificate. All four StagePaths fields follow.

The precise sufficient supply is `CdxSolUltraConvexRealPatchSupply`: on the
original enriched input, construct one S2 with the actual V2 round-one witness
and a certificate on every one of that same handoff's branches. The two
terminal implications are **conditional on that single named proposition**;
it has not been discharged. The last implication uses the frozen
`swRootWire_hP1A_v3_of_enriched_v3b_supply` and does not import Final.

## Geometric audit / remaining work

1. `SwCaseAAlt_05` L408 fixes the trigonometric offset of a real chart. Its
   L512 adapter consumes rather than constructs `hPatch_realChart`,
   `hOutside_full`, `hExit`, and `hTor_clear`. The new 03 removes only the
   separate exit-path premise for convex footprints.
2. `ChildALead_08` L705 and L801 take a supplied ambient map and support; the
   latter takes a supplied crossing-clearing premise. At genuine self-hits
   its one-sheet ambient-support hypotheses conflict with clearing. The
   compiled source-local replacement in `CdxAstraV3B_02P` works on separate
   parameter disks, but requires annular agreement and obstacle avoidance.
   `CdxUltra25B_85` supplies individual transfers with distinct/self-hit
   deletion identities, not the simultaneous full-disc wall-patch and
   framed-rim equalities.
3. `CdxAstraV3B_02F1` chooses fresh oc, S1, sep, G, Sel. The root supply is
   universally quantified over a **given** S1 and sep. Its internal donor-bank
   and exterior-tube construction is appropriate for that fixed input.
   The exterior-tube conclusion specifies core circles, whereas the
   `ChildALead_08` exit annulus has full attaching-region identities. The
   pointwise full framed seams from the two excised source flanks to those
   donor tubes still need construction.
4. The original selected punctures encode core-core intersections of G, not
   literal B-wall intersections. Generic open cores avoid the prepared wall;
   the new corridor has to create the modeled wall contact. This cannot
   follow from the abstract transverse chart at the selected point alone.
5. The global branch/puncture index is not assumed finite. A finite local
   composition is legitimate per branch, but the global compatibility,
   mutual body and top-cap avoidance and diameter bounds must still be
   supplied for the whole family. Producing donor estimates does not yet
   produce the globally separated branch bodies and caps.
6. Newly landed `SwAlphaBody_03` certifies real-wall affine segments and
   transports them across the puncture reparametrization, and
   `ChildALead_09` certifies model patch formulas and conditional collar
   splicing. Both still consume the corresponding actual patch data;
   neither supplies the unrestricted geometric handoff.

The root endpoint is not newly closed. In particular a standard-three
kernel dependency list on an implication is **not** verification that its
explicit proposition argument is inhabited.

## Build and scope notes

Each build used the required `zsh ../tmp/lean_slot_exec.sh env PATH=".../lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<module>`.
All three final builds succeeded. Builds waited for the shared limiter (10 slots under current load).
Lake replayed existing warnings in read-only dependencies, including
an unused simp argument in SwCaseAAlt_05; no claim of zero warnings across
the entire dependency graph is made. No edit to those files was allowed.

## Subsequent endgame pass (2026-12-08)

**Still PARTIAL.** The prior three source and compiled artifact hashes above
were rechecked and are unchanged. This pass attacked the ambient self-hit
issue on a literal prepared input and relaxed the overly rigid normal
coordinate equality while preserving full-width wall membership.

### 03B_ActualSelfHitObstruction4D — actual fixed-family counterexample to the push method

Mandatory target build succeeded (4696 jobs; target 43 s; zero target-module
warnings). The following declarations each printed
`[propext, Classical.choice, Quot.sound]`:

- `cdxSolUltra_same_cap_postcomposition_preserves_actual_selfHit`
- `cdxSolUltra_same_cap_postcomposition_cannot_clear_actual_selfHit`
- `cdxSolUltra_actual_both_sides_selfHit_no_common_postcomposition`

All in `Poincare4DModern.Core`. Source:
`BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03B_ActualSelfHitObstruction4D.lean`.

Source SHA-256: `01183dacd8f581368835dc8e4500360c006d5751ec1a38ea798987547dc06cdf`.

Compiled .olean SHA-256: `b2bf4ce2ddd02e18acd340c1bcbffc17a42e34c902bfd25d5d39d96d74f2c43c`.

The third theorem applies the compiled `cdxAstra25_real_fixed_family_wide_plan_obstruction`
to an actual prepared DET input, not a hypothetical abstract self-hit.
For each control radius there is one legitimate original family with a
nonempty selection type such that EVERY selection has both A- and B-side
self-hits. Any common postcomposition (even an arbitrary map, not just a
diffeomorphism) sends the two equal original images to the same new image.
Thus no positive-radius source neighborhood around the selected point
can satisfy the proposed separation property. The source-local replacement
and donor surgery route is not refuted; neither is the enriched supply.

### 02B_ArbitraryWidthAssignedDonorCollars4D — variable normal width receiver

Mandatory build succeeded, target 9.7 s, zero target-module warnings.
`cdxSolUltra_assignedDonor_variableWidth_receivingCollar` printed exactly
`[propext, Classical.choice, Quot.sound]`.

Source SHA-256: `87a05b700e055c55bb06b27fa9c420531571a82bb188313fa2a85fc67d4a6ed5`.

Compiled .olean SHA-256: `0fef6c606bb426dd5682743f29ff17847f678bb8a8d9813c70fd12469094f340`.

For a fixed assigned actual donor a single radius strictly between 0 and
1/4 works for every positive incoming normal width at most 1 and both
reflection choices. The regular receiving collar expands to the literal
full framed donor rim, is open-clear of the donor, is contained in the
donor envelope, and has closed union clearance and the stated diameter
control. The incoming full-frame identity with the exit/exterior tube
is still an unsolved seam, not an equality inferred from coincident
core circles.

### 02A_ActualTwoFlankSourceCollars4D — both actual source flanks

Mandatory build succeeded, target 13 s, zero target-module warnings.
Both declarations printed exactly `[propext, Classical.choice, Quot.sound]`:

- `cdxSolUltra_twoFlank_sourceCollars`
- `cdxSolUltra_actual_selected_twoFlank_sourceCollars`

Source SHA-256: `91cf29b7227977937beb25f2392d88b15d7878da7831f95347c0580bc6086a65`.

Compiled .olean SHA-256: `36a7153854a847d51cc4d45de1411c93c0f6df838cfee50a89f12a65d76cf8f9`.

On the original fixed G, Sel, p (including self-hits), the actual theorem
chooses both flank disks and full regular framed collars, with disjoint
closed collars, old-obstacle and full B-wall clearance, and
`extra05_r1WhitRadius` control. This does not identify the source collars
as exit rims of a constructed signed-wall finger. Combined with 02B,
it certifies source and receiving frames separately but does not assert
a regular connecting annulus with both full frame identities.

### Updated dependency/route audit

- The compiled `cdxUltra25_generic_open_base_thresholds` gives the original
  generic caps, after normal thinning, full open-fiber clearance of the
  B wall and own Stage-1 torus from the prescribed Stage-1 data. It is
  applicable before changing the actual source patches. It does not
  guarantee clearance through the newly transported transition collars.
- Newly compiled `CdxAstraV3B_02D` and `02G1` provide actual selected
  clean charts and pairwise disjoint, locally finite exterior annuli for
  fixed assigned donor banks. The latter still specifies incoming and
  outgoing **core circles**, not complete framed seams. Newly compiled
  `Sub24Prot_04B0` supplies normal expansion at the donor; `ChildALead_10`
  supplies model exterior-shell legs and their lift to a real torus map.
  These do not identify the complete exit frames of the required source
  modification with the exterior annulus frames.
- On a cap initially avoiding the full B wall, a transport wholly preserving
  the wall complement cannot create a nonempty signed-wall footprint.
  Thus a clean chart at the original double point, though fully useful,
  is not itself a chart of the demanded real-wall contact.
- `SwM1Donor_03`'s proposed top-cap builder requires clearance from
  dynamic body obstacles; static/other-donor clearance alone does not
  establish clearance from the actual newly spliced source and tube bodies.
- No source-level declaration of either requested unconditional Ultra
  theorem was found. The frozen Final file contains the three literal
  `PENDING_SLOT_*` identifiers and has no compiled final target artifact;
  V15's one-pillar theorem is the existing conditional downstream route.
  Frozen Final files were not changed in this lane.

### 01A_ActualSelectionWallGuard4D — uniform initial clearance and simultaneous source charts

Mandatory build succeeded (4857 jobs, target 10 s), zero target-module
warnings. All nine declarations printed exactly
`[propext, Classical.choice, Quot.sound]`:

- `cdxSolUltra_compactInterior_fullFiber_clear`
- `cdxSolUltra_fullBWall_subset_generic_openObstacle`
- `cdxSolUltra_actual_generic_openCore_clear_fullB`
- `cdxSolUltra_actualSelection_fullFiber_guards`
- `cdxSolUltra_actualGeneric_allOpenFullFiber_clear`
- `cdxSolUltra_actualSelection_disjointCleanRooms`
- `cdxSolUltra_actualSelection_controlledCleanCharts`
- `cdxSolUltra_cleanPush_selectedCore_avoids_fullB`
- `cdxSolUltra_no_centralRealWallPatch_by_cleanPush`

Source SHA-256: `067eb57e5469444c53dffae105e29c76055e6115e51fa717419154b9f62b412b`.

Compiled .olean SHA-256: `75a786163a4831309e0e155ade88c88fa7c115f5c16a0d3ff5cd38b6ed1c1a9a`.

For the original G and Sel, the module certifies selected and retained
source normal-fiber guards, chooses a thin regular family preserving cores,
attachments, range envelopes and outer collar with full normal-disc
clearance over the whole original open base under the given Stage-1 data,
and specializes the newly compiled actual selected crossing charts into
a simultaneous pairwise disjoint locally finite family of real clean
rooms with exact local two-plane tests. The final two theorems prove that
a push confined to the clean B-wall complement cannot induce the central
contact of the signed-wall formula. This isolates the needed geometric
transport outside the original clean crossing rooms. A donor's unthinned
B rim, rather than the actual Stage-1 partner's attaching rim, is a
possible destination to investigate; no compatible source-local corridor
or legal final splice to it is claimed.

### 03A_SignedFiberImageSupply4D — relaxed real-wall certificate through the frozen root

Mandatory build succeeded (4870 jobs, target 9.6 s; shared limiter wait
substantially longer); zero target-module warnings. Every one of the
following declarations printed exactly `[propext, Classical.choice, Quot.sound]`:

- `cdxSolUltra_convexRoom_joinedIn`
- `cdxSolUltra_signedFiberImages_of_exact`
- `cdxSolUltra_signed_scaled_normal_parameter`
- `cdxSolUltra_signedFiberImages_wall_iff_of_scaled`
- `cdxSolUltra_signedFiberImages_wall_iff`
- `cdxSolUltra_signedFiberImageSupply_of_exact`
- `cdxSolUltra_stagePaths_of_signedFiberImages`
- `cdxSolUltra_enriched_v3b_supply_of_signedFiberImageSupply`
- `cdxSolUltra_hP1A_v3_of_signedFiberImageSupply`

Source SHA-256: `7338da8c66b83690512f16c99f9c187709dc6f36a4205d26bab5ad0126c41e06`.

Compiled .olean SHA-256: `bc8ae6f50b3032099b7cbf79718d928679919d1ff4c2d49db53e82e1b9a186af`.

The new `CdxSolUltraSignedFiberImages Qv st` certificate requires
pointwise image inclusion: for every actual physical normal
`v : ClosedD2`, some chart normal `z : ClosedD2` (possibly depending on
both base and physical normal parameters) yields the indicated real chart
value. The wall test is independent of z, so exact physical normal
parameter equality is unnecessary; in particular signed contractions
of width at most 1 are admissible. Only the bad footprint, not the entire
patch, must lie inside the 3/4 collar. An intermediate circle, two
convex ray exits, and a circular arc prove local connectivity from convex
footprints with no extra exit hypothesis. The four StagePaths fields are
therefore obtained on the same actual stage. The old exact certificate
and supply imply the relaxed versions, with the identical Stage-2
handoff and round-one witness.

The endpoint is still explicitly conditional:
```lean
cdxSolUltra_enriched_v3b_supply_of_signedFiberImageSupply :
  CdxSolUltraSignedFiberImageSupply → SwRootWireEnrichedV3BControlledSupply
cdxSolUltra_hP1A_v3_of_signedFiberImageSupply :
  CdxSolUltraSignedFiberImageSupply → Poincare4DModern.Core.hP1A_v3
```

### Certification summary and remaining exact obligation

All five new modules (01A, 02A, 02B, 03A, 03B) have successful compiled
artifacts, newer than their hashed sources. Their 24 printed declarations
all use the standard three axioms; across all eight Ultra modules,
the 37 recorded print results have exactly the same standard three.
All eight target trace logs were checked for warnings/errors (none in
these modules). The full build DAG still replays existing frozen
dependency warnings. The source token scan found no declarations/tactics
using the prohibited proof escapes, and no Ultra module imports Final.
The mandatory wrapper was used for each build; the shared limiter
added queue delay, not a proof timeout.

The remaining sufficient producer is precisely an inhabitant of
`CdxSolUltraSignedFiberImageSupply` or directly
`SwRootWireEnrichedV3BControlledSupply`. The new certificate weakens a
real normalized-frame requirement; it does not generate the geometry
from bare input. A viable producer must construct source-local surgeries
on the original actual selected/retained sheet data (including self-hits),
carry the source into the genuine wall chart with full-width transition
control, attach both excised flank rims to the assigned donor receiving
frames by pointwise full framed seams, and produce an actual family of
Stage-2 gropes and top caps with their mutual/dynamic-body avoidance,
finite double-point witnesses, and budgets. These must coexist on the
same Stage-2 handoff that carries `V0Round1WitnessV2` and the local
certificates for every branch. Existing independent source and donor
collars do not by themselves yield a connector; existing core-circle
identities do not imply framed seam identities.

**Conclusion: partial theorem progress plus an actual fixed-family
obstruction to the common ambient push method. Neither requested
unconditional Ultra declaration was proved. Do not mark ROOT READY.**

## Third endgame pass (2026-12-08): fixed-input partial closure and geometric blockers

**Status remains PARTIAL — not ROOT READY.** This pass used the new compiled
siblings as they landed (including 02Q, 02R, 02S, 02T, 02U, 02V, Sub24Prot_04D,
SwPosGenus_02/03, Sub24_07D, SwRootWire_06, and SwMultiGlue_02). We did not
change the frozen statements, the Final file, or a sibling module.
The following are new results on the original fixed prepared input, not
claims of a universal positive-genus construction.

### Actual selected-input cases that are now discharged

- **03D** constructs the actual controlled invariant on every legal input
  whose selected global puncture index is empty. It obtains the existing
  V3 round-one witness from the actual selection, then converts its
  open-body clearance to the four V3B StagePaths fields on the very same
  Stage-2 handoff. This includes every local-fill branch, the initial
  collective core-injectivity case, and the case of no parallel
  branches. The Lean equivalence
  `cdxSolUltra_enriched_supply_iff_nonemptySelection`
  now gives an exact restriction of the remaining universal input class:
  it suffices to construct the controlled invariant on an inhabited
  selected-crossing family. (The proposition still requires the actual
  underlying prepared inputs; it does not assert that selected families
  are globally finite.)
- **03E** handles individual zero-selected-puncture branches within a
  genuinely mixed selection. Against any prescribed closed dynamic
  obstacle disjoint from that branch's original core and complete
  attaching rim, it constructs an injective, normally thinned cap with
  unchanged core and every field of `Extra05ESub25EmbeddedBody`, including
  open full-width B-wall clearance. It then constructs a literal
  height-one grope with the V3B path invariant, exact Stage-1 seam,
  avoidance of the dynamic obstacle by body and open caps, actual body
  budget, finite top-cap double points and both `CdxUltra25TopCapGood`
  families. This is not merely the all-empty global case from 03D.
- **03F** constructs all those embedded zero-puncture caps simultaneously,
  avoiding the same prescribed closed dynamic obstacle, with pairwise
  disjoint full frames in locally finite rooms. It preserves each
  original core and full rim. No global finite assumption appears.

### Fixed-input pre-surgery geometry and obstruction audit

- **01B**: every open Stage-2 base fiber of either side lies outside
  every Stage-1 body. The exact original-offset signed wall center is
  on the actual original B-partner attaching core, hence in Stage 1;
  it cannot be kept as an interior point of a valid Stage-2 base.
  This holds for distinct branches as well as self-hits. It is a method
  obstruction, not a refutation of the supply.
- **01C**: an alternative genuine full B-wall center exists at every
  assigned donor's independently chosen offset (unthinned B-basis rim).
  It lies outside every Stage-1 body, both banks' half-thinned donor body
  unions, and the Whitney obstacle; different full donor envelopes give
  distinct centers. Positive closed-ball clearance rooms are furnished
  at these actual centers. This avoids the original-offset obstruction
  but does not yet construct a source-local corridor to the room.
- **02C**: both original source flanks can be made arbitrarily small within
  the chosen open crossing room. The two-flank bank is simultaneous,
  compact per puncture, locally finite, with disjoint carriers and closed
  whole union clear of the full prepared B wall and all main A and exact B
  cores. This concerns the original pre-surgery source collars.
- **02D**: the fixed two-bank donor exterior annuli from Sub24Prot_04D can
  be chosen with full pointwise framed endpoint identities and joint
  clearance against the entire old two-flank source bank; they are
  pairwise disjoint and locally finite and the combined closed union
  avoids the main cores. This is *not* an equality of source and torus
  endpoint frames.
- **03C**: actual kept source domains are simultaneously thinned
  (without changing their original cores or full attaching rims), with
  injective, pairwise-disjoint locally finite kept frames; their union
  is closed, avoids both M1 core families and all retained bases, and the
  open-base part avoids the full B wall. Arbitrary additional closed
  per-branch obstacles can be avoided whenever the kept core and full
  attaching rim avoid them. The compiled exterior tubes can avoid this
  whole kept-source obstacle, with **core-circle** endpoint identities.
  General local-finiteness and compact body-envelope lemmas eliminate
  a spurious global-finiteness assumption for closing eventual obstacles.
- **03C1**: the full original attaching rims, A and B, miss every actual
  strict 5/16 torus neck, and the kept-source obstruction may be chosen
  to miss these strict necks. The compact **inner** kept-source union
  misses the whole Stage-1 family. The full-framed 04D exterior tubes
  can therefore be chosen to avoid this inner union and additional
  Stage-1-clear closed obstacles, with pointwise full framed endpoint
  identities. Existing 04D requires whole-torus clearance of its extra
  obstacle, so the omitted outer attaching collars are not yet proved
  clear of these full-framed tubes. The strict-neck separation identifies
  a useful weaker premise for a future 04A/04D refinement.

### Why the target still does not follow

The newly compiled 02Q/R/S/T/U/V chain now supplies actual selected or
two-flank center transfers, controlled source support, and donor poles.
The transferred poles lie in the forbidden retained Stage-1 base, and
must be excised; center matching does not imply equality of framed rim
maps or a smooth seam chart. In 02V the exterior tube at the pole is
`Φ_B(z + ρ_pole • refl ξ, R_hi • θ)` with `1 < R_hi < 9/8`, not merely
the point `Φ_B(z,0)`. An inverse-coordinate transition with sufficiently
large normal radius would have to be established for a splice; ordinary
local transversality only gives an unspecified positive neighborhood.

The actual half-offset/donor-offset B-wall points and the physical
flank collars are now available instead of merely hypothetical points.
There is still no producer of the simultaneous regular finger patches
that have exact or contractively reparametrized real-wall full-disc image
membership, the compatible two excised framed flank connectors, all
required disjointness from retained Stage-1 and new dynamic bodies, and
the body/top-cap diameter estimates on the same positive-genus family.
The `SwPosGenus_02/03` top-cap factory consumes dynamic obstacle
clearance from the angular reserve; this is not an automatic property of
the entire generic cap family.

In particular an inhabited `S2BPuncIdx Sel` need not be globally finite.
Every construction of finitely many local modifications has to be
performed per branch and the countable/local-finiteness arguments used
for global disjointness and closed obstacles. The universal
`SwRootWireEnrichedV3BControlledSupply` remains the missing proposition.
`CdxAstraV3BControlledSupply` quantifies over the weaker nonempty-sep
input; the enriched special route can close the frozen root without
proving that stronger universally quantified supply, but neither has
been discharged here.

The frozen Final target remains untouched and still contains its three
`PENDING_SLOT_*` references; no unconditional Final build/axiom audit
is claimed. Standard-three dependency checks on the proven implications
do not establish the missing explicit geometric proposition argument.

### Additional actual donor and transfer audit

- **02E** proves rigorously that the exact 02U two-flank pole-transfer
  mechanism, with sufficiently small separated source cutoffs (under
  arbitrary positive prior cut limits), can preserve every original
  selected crossing. Both displaced flank points reach their two
  assigned donors, while the original selected *and retained* full
  normal fibers are fixed pointwise and the original core hit equalities
  still hold on the resulting common family. This is a further precise
  reason not to mistake a two-tip transfer for the central finger
  surgery. A later central source-local modification is not refuted.
- **02F** removes the global finite-index hypothesis in the donor-mark
  clearance construction. The actual singleton crossing marks form a
  locally finite closed family; each compact receiving corner chart
  meets only finitely many. Taking label-wise cutoffs jointly with the
  top-cap threshold produces two banks of actual full donors avoiding
  *every* original selected crossing mark. The complete thinned top
  cap framings avoid Stage 1, all crossing marks, and all foreign full
  donors; each cap has finite double points and the genuine
  `CdxUltra25TopCapGood` properties. Both donor banks and combined
  top-cap full framings are locally finite. This does not yet make
  the caps avoid the later, modified source and connector interiors.

### Same-handoff mixed direct assembly completed (03G)

The compiled `cdxSolUltra_controlledInvariant_of_positiveBranches` now
constructs the entire literal `CdxAstraV3BControlledInvariant` at the fixed
original S1, sep, G, Sel **from a provider on only branches whose
`Sel.P x ≠ ∅`**. The provided positive branches must satisfy
`CdxSolUltraHalfBranchOK` (the individual half-radius V3B geometry,
children, clearances, and budgets), pairwise body disjointness and
open-cap-vs-other-body clearance. Their body/open-cap union must lie
inside a closed dynamic envelope disjoint from every zero-selection
branch's original core and complete rim.

The proof constructs the zero-puncture family itself using 03F and the
embedded-grope builder (including all individual direct branch
requirements), combines the two families by dependent case selection,
proves inter-family disjointness using the closed envelope, and applies
`sub24_07D_controlledInvariant_of_direct_v3b_branches` at radius 1/2.
No new Stage-1, sep, G, or Sel is chosen. The resulting handoff contains
the very same witness and StagePaths on all branches. This is a genuine
reduction of the mixed case to positive branch geometry only; it does
not produce the required positive-branch family or the closed compatible
envelope unconditionally.

### Third-pass final build/axiom receipts

All the following new modules were successfully built with the mandatory
`lean_slot_exec.sh` wrapper using the specified Lean 4.35.0 toolchain.
Target-module warnings/errors are zero in their final trace logs; existing
dependency replay warnings remain outside the authorized edit scope.
The following source and compiled .olean SHA-256 receipts and dependency
lines are extracted from the actual final files and Lake trace logs.

#### 01B_Stage1AttachingCenterExclusion4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01B_Stage1AttachingCenterExclusion4D.lean` (12912 bytes)
- Source SHA-256: `8d21ccc509f495b74428d184f155080b576b19903950b0978f3bf9b3fb7c11e8`
- Compiled .olean SHA-256: `26e5e70825266f6b1d3ec7f28a79b2556f810c5b38977757b78dec569f384751`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_modelBase_open_avoids_own_attaching' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_modelBase_mem_branchBody' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_branchBase_open_avoids_seamStage' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_stage2_A_openBase_avoids_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_stage2_B_openBase_avoids_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_center_actualParB_mem_attachCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_center_actualParB_mem_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_stage2_A_no_actualParB_center_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_stage2_B_no_actualParB_center_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 01C_AssignedDonorFreshRealWallCenters4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01C_AssignedDonorFreshRealWallCenters4D.lean` (11556 bytes)
- Source SHA-256: `84a2fbfb985184e9759575fc68279db7f91ddd595cd448c183a4d74bd83f8980`
- Compiled .olean SHA-256: `43729ed554f3fc0cc40391af2fe4ebc782688d2956fc71629ee02aaf0ebac716`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_donorB_center_is_realWall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_assignedDonor_realWallCenter_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_twoBank_realWallCenters_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_assignedDonor_realWallCenter_clearRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 02C_SimultaneousSourceFlankCollars4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02C_SimultaneousSourceFlankCollars4D.lean` (12485 bytes)
- Source SHA-256: `27e88162a32c64744ee4134e26db38995cb762c757d440ba676dcbe82f9f9eca`
- Compiled .olean SHA-256: `864c7f494736086b7ab26da3b384ef60e17bfa67699f933cd098a471e8a7594d`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_selected_twoFlanks_relative_openRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_simultaneous_twoFlank_sourceCollars' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 02D_FramedExteriorWithSourceBank4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02D_FramedExteriorWithSourceBank4D.lean` (8334 bytes)
- Source SHA-256: `e4440217e2b27d092189c4826ddaf9bc73853d73e3faf5074df762bef9db2031`
- Compiled .olean SHA-256: `870a16e85a4513a18587646c50e83e15f0690171c17d94e68b57389e24e2e952`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_sourceFlankBank_framedExterior_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 02E_FlankTransferOriginalHitAudit4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02E_FlankTransferOriginalHitAudit4D.lean` (7886 bytes)
- Source SHA-256: `43c275cd3ca53733a80ac2456fbcf05c8e928f5eed9a87eef40e1650365f474f`
- Compiled .olean SHA-256: `e09904141cdde5bcbdf6182a3ca66e6ad4ccb0659cf2aab8858fd8f2fe2901d1`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_sourceFlank_separated_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_original_center_fixed_by_flank_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_twoFlank_pole_transfers_preserve_original_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 02F_GloballyCappedCrossingDonors4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02F_GloballyCappedCrossingDonors4D.lean` (10746 bytes)
- Source SHA-256: `fc407102af375f155c1403025f9d5f267b54dd2a372f600ec9814bf21e727041`
- Compiled .olean SHA-256: `6c3af0d0c551ccd0daf0822fea0c308fbf0a33fe553e80e5a78af82e058cb325`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_cap_selected_donors_off_all_crossings' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 03C_KeptSourceTubeObstacles4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03C_KeptSourceTubeObstacles4D.lean` (14525 bytes)
- Source SHA-256: `71ba36ae55538a5209c57c78c8a695ae7cc730bc89f74002e1dda4c7298fc15d`
- Compiled .olean SHA-256: `1f73c09e5bd0d0782b59462d9fa8e0e9c1f2f15ea2d2f61f9b26757b662bdf47`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_keptSource_closed_preDonorObstacle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_keptSource_disjoint_exterior_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_locallyFinite_groupBy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_actualBodyEnvelope_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 03C1_InnerKeptFramedExteriorTubes4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03C1_InnerKeptFramedExteriorTubes4D.lean` (18349 bytes)
- Source SHA-256: `aab9aabb5cc206c61ea856462423a6f02044c1ec56f9685ed8f858204473ebd3`
- Compiled .olean SHA-256: `c9bb6637584db9443e05107e422dcf7119e34b88635190bcbaea9eeb44c6f6a8`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_model_basis_outside_strictNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_actual_parBdry_disj_strictNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_keptSource_stage1Clear_innerObstacle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_keptSource_innerObstacle_framedExterior' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 03D_EmptySelectionControlledSupply4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03D_EmptySelectionControlledSupply4D.lean` (9014 bytes)
- Source SHA-256: `7c9c4a2f0fa0b5078851193ed3fc62bdf195f44915bf37274ebdef635ff0d18c`
- Compiled .olean SHA-256: `03cc86c88bae661f036d5f6f79430a38c357bfc0c9245238fafafa06400d0675`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_controlledInvariant_of_actualV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_controlledInvariant_of_emptySelection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_controlledInvariant_of_initial_joint_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_controlledInvariant_of_noParallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_enriched_supply_iff_nonemptySelection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_hP1A_v3_of_nonemptySelectionSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 03E_MixedEmptyBranch4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03E_MixedEmptyBranch4D.lean` (18107 bytes)
- Source SHA-256: `884a00ca3a4e0fe29dcbd45ee038142a0cafc29eebd67bcece138b2e4eb4f301`
- Compiled .olean SHA-256: `0d76abdcadadeef8c9657ddf09ad7a8a931ed740befe1d09f88fe26fb12ac553`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_emptyBranch_embedded_avoiding_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_emptyBranch_v3b_avoiding_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 03F_SimultaneousEmptyBranches4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03F_SimultaneousEmptyBranches4D.lean` (6904 bytes)
- Source SHA-256: `542ed10888ed218992e70673fe7a1c3a49d56c0f45aced0850bcfd6475f396e9`
- Compiled .olean SHA-256: `3d40d97f2e2e80d48c3daaea519e78ad6c0ec4af79d740d546625de5687a99d5`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_simultaneous_emptyBranch_embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 03G_MixedDirectControlledAssembly4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03G_MixedDirectControlledAssembly4D.lean` (12257 bytes)
- Source SHA-256: `84d0265dbb29cb06da3a51e340069620a924288b55b5ecf14a89f00bec7caaae`
- Compiled .olean SHA-256: `438922c7ddfe62a70df9b03d756e391982e255cc57f759910109801085a4be24`
- Final trace: no warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_halfBranch_of_embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_controlledInvariant_of_positiveBranches' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Final third-pass audit:** 12 new verified modules, 39 new printed
declarations. Across the complete exclusive Ultra prefix: 20 modules,
76 printed declarations, exactly the standard three kernel dependencies
on every printed declaration, no target trace warnings/errors, no proof
escape tokens in the source scan and no Core imports of Final. All
compiled artifacts were present and at least as recent as their sources.

**Unconditional root closure remains OPEN.** No declaration named
`cdxSolUltra_enriched_v3b_supply_uncond` or
`cdxSolUltra_hP1A_v3_uncond` was created. The positive-selected-puncture
geometric construction, its complete framed seams and dynamic body
avoidance must be proved before either statement or the unconditional
Final endpoint can be certified. Do not mark ROOT READY.


## Fourth endgame pass — actual destination boxes, capped receivers, and mixed assembly

**Status: PARTIAL — unconditional closure NOT established.** Seven additional
exclusive-prefix modules are verified. The actual selected-crossing destination
geometry and receiver geometry are now substantially stronger, but the
source-local full transition and the simultaneous global framed seam construction
remain unproved. The following receipts refer to the final successful target
builds (using the required Lean 4.35.0 slot wrapper), not any intermediate failed
builds.

### 01D_SimultaneousFreshWallPatchRooms4D

Both assigned donor banks admit disjoint static patch rooms at their fresh
wall centers. The rooms avoid Stage 1, half-thinned donor bodies, the
Whitney obstacle and all original generic cores (including the attaching
centers). A positive radial/tangential interval and a positive normal
angular scale give the literal signed wall map for the whole ClosedD2.
This result uses a small tangential interval, not the two exterior flanks.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01D_SimultaneousFreshWallPatchRooms4D.lean` (14562 bytes)
- Source SHA-256: `7cb8d69ce107aa50858b38d81d2498478f2940098ee2b892aa54f5b0e3befaa5`
- Compiled .olean SHA-256: `64e9b9fcd65e1833436a58ba557880065f0007865c0917420ed2a2e11a5f12da`
- Target trace: zero warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_realWall_fullNormal_smallPatch_in_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_fresh_wallCenter_avoids_original_cores' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_twoBank_fresh_realWall_patch_rooms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 01E_ActualSourcePullbackBoxes4D

For the actual transferred selected centers, the source-to-wall coordinate
maps are smooth and injective, with bijective derivative throughout
smaller product neighborhoods. The actual map equals the regular wall
chart composed with that map, yielding the exact wall membership test
on each positively scaled closed normal disk. The coordinates can mix
base and normal directions; the theorem does not establish the required
fiber constancy for that original base parameter.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01E_ActualSourcePullbackBoxes4D.lean` (11414 bytes)
- Source SHA-256: `523918a8249a492abc0d9ca36e6d6da433a6e2322acfcfddc4968c6dba0702a1`
- Compiled .olean SHA-256: `cd657c39548e8042f6941d02fd1eca686d060659f458544d569a29e8f6998ed6`
- Target trace: zero warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_sourcePullback_box_of_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_actual_selected_wall_sourcePullbackBoxes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 01F_ThreeSiteAffineWallGap4D

This is a certified obstruction to the naive three-disjoint-site
affine-strip upgrade, on the very same cap family obtained by the actual
three-site transfer. One third of the positive flank displacement is
outside all the source supports, so its complete normal fiber retains
the original framing. Its core is therefore off the full B wall,
whereas any affine signed-wall central line with flank value of absolute
value at most 2 would map this intermediate point onto the wall
(the angle obeys the usual absolute sine bound 1/2). This proves that
the three marked-point equalities do not yield a whole affine strip:
a continuous transition surgery really is needed. It does not refute
source-local finger surgery or the controlled-supply proposition.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01F_ThreeSiteAffineWallGap4D.lean` (11135 bytes)
- Source SHA-256: `e1bcfe719d59064e1727cc01df2a5915df9f1c20361c5926d2f092dfa411eeb7`
- Compiled .olean SHA-256: `6fc95c2666da5202a7288e1a587959079905ad116ce50bacfd8dac7926100650`
- Target trace: zero warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_threeSite_middle_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_middle_not_affineWall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_actual_threeSite_transfer_has_affineWall_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 01G_ActualEmptyBandFullWallDocks4D

On the fixed original selection and two assigned donor banks, constructs
positive per-corner donor offset floors using finite fibers of the
partner-base map, then consumes the newly compiled Sub24Seal_07
empty-band dock theorem. The actual dock boxes have the complete closed
tangential interval |w| <= 2 and the full ClosedD2 normal disc; they are
pairwise disjoint and locally finite, miss all static dock obstacles and
both full donor banks, are regular and injective on the open model box,
and satisfy the literal full-width B-wall iff. Both strict flanks
w = +/- 3/2 are clear. This closes the destination-box geometry, not a
map of the selected source into that box.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01G_ActualEmptyBandFullWallDocks4D.lean` (9048 bytes)
- Source SHA-256: `a2e7ad6e672b02ee7ca97cb67f5026013ce54002d368dd8715f0bb94e507c0d0`
- Compiled .olean SHA-256: `355edce7894312d67376bd932b4064a7d2bb2a6e0b09e824039883daf1d799ed`
- Target trace: zero warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_actual_twoBank_donorOffset_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_actual_selected_fullWall_emptyBand_docks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 02G_CappedReceiverInsideFullDonor4D

The half-normal donor image lies in the interior of the full donor
envelope. Consequently receiving collar absorption and seam smoothing
can be performed inside the assigned full donor without an externally
given smoothing room. On the two-bank family the receiver has an exact
variable-width incoming frame, unchanged A and B basis maps, a regular
injective model map, diameter control and clearance of Stage 1, the B
wall, original marks and every open top cap. Its containment in the
assigned full donor makes the receiver bank jointly disjoint. This
does not identify the incoming source/connector rim with that receiver.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02G_CappedReceiverInsideFullDonor4D.lean` (14889 bytes)
- Source SHA-256: `7ae1f2b09923c4cfd100fcc67be61fe98b4bbd7ed5dad59d56cd7bb3b713f0b5`
- Compiled .olean SHA-256: `d9c1efed3584c0a5404ab6caaa5f74be0f24f95e7227335b15815bce5ced9f84`
- Target trace: zero warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_halfModel_image_mem_fullInterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_absorbed_capped_receiver' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_twoBanks_absorbed_capped_receivers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 02H_CappedDonorsAndKeptFramedExterior4D

Constructs the same actual two capped donor banks, retained-source
framings and locally finite full-framed exterior annuli together, with
the entire full top-cap envelope as an automatically closed and
Stage-1-clear exterior obstacle. Every full top-cap framing avoids every
exterior annulus; every open top cap avoids all half-normal donors.
Retained inner source data are also protected. Full endpoint equalities
are retained at the Stage-1 shell and donor pole; they do not yet give
the continuous connector from the new finger flank to the receiver.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02H_CappedDonorsAndKeptFramedExterior4D.lean` (11605 bytes)
- Source SHA-256: `317b1418ad53411b5fa3b16f5cbdae23e4a220994e753df710f246a37e40eb74`
- Compiled .olean SHA-256: `3e7f7954e197331ae395fa5bf926d65c0746a1e468edc419733c15c2b75b11dd`
- Target trace: zero warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_fullTopEnvelope_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_fullTopEnvelope_stage1Clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_openTop_clear_allThinDonors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_cappedDonors_keptSource_framedExterior' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 03H_ClosedPositiveBranchEnvelope4D

Every positive HalfBranch has compact full carrier equal to the union
of its body and open caps. Diameter control and the shared original
attaching rim imply local finiteness; the family union is closed.
The positive branch automatically avoids every other attaching rim.
The existence of the closed compatible envelope required by 03G is
equivalent to pointwise avoidance of original zero-selection cores,
and that reduces to avoidance of their open cores. This removes the
separate closed-envelope, local-finiteness and rim-avoidance premises.

The new sufficient producer is CdxSolUltraPositiveCoreAvoidSupply.
It still requires actual positive HalfBranch witnesses on the fixed
original G and Sel, their pairwise body/open-cap-vs-body disjointness,
and avoidance of original zero-selection cores. From that producer,
the new conditional theorem reaches the literal unchanged enriched
supply and then the literal frozen hP1A_v3.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03H_ClosedPositiveBranchEnvelope4D.lean` (14408 bytes)
- Source SHA-256: `c597e291a5bde784bdddba7a5020367bb9a4ecded2249a44267dcb7d243da562`
- Compiled .olean SHA-256: `42f7e3402c8284f887dfeb052f35400535e5abec2f6221591e20fb37f12dd4ed`
- Target trace: zero warnings/errors.

Lean dependency output (whitespace normalized):
```text
'Poincare4DModern.Core.cdxSolUltra_heightOne_body_openCaps_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_heightOne_body_openCaps_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_positiveBranchCarrier_locallyFinite_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_halfBranch_avoids_other_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_positiveEnvelope_exists_iff_coreAvoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_positiveBranch_coreAvoid_iff_openCoreAvoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_controlledInvariant_of_positiveBranches_coreAvoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_enriched_supply_of_positiveCoreAvoidSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_hP1A_v3_of_positiveCoreAvoidSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Exact remaining route

The strongest endpoint produced in this pass is

```lean
cdxSolUltra_enriched_supply_of_positiveCoreAvoidSupply :
  CdxSolUltraPositiveCoreAvoidSupply → SwRootWireEnrichedV3BControlledSupply

cdxSolUltra_hP1A_v3_of_positiveCoreAvoidSupply :
  CdxSolUltraPositiveCoreAvoidSupply → Poincare4DModern.Core.hP1A_v3
```

Both have the standard-three kernel dependency list, but both have the
displayed unproved proposition argument. Neither is an unconditional theorem.

The newly compiled sibling modules CdxSolV3B_13 (three marked-point transfers),
CdxAstraV3B_02T1/02T2 (local coordinate germs), 02Y1/02Y2/02Y3 (supported
coordinate changes and orientation correction), CdxSolV3B_14 (regular dock
expansion), Sub24Seal_07 (empty-band wall boxes), SwCaseAAlt_08 (uniform
offset wall clearance), and Sub24_08C (conditional assembled grope) have
been checked for their interfaces. They are not unconditional producers
of the required entire positive Stage-2 branch family. In particular:

- Static full-width destination boxes now exist even disjoint from BOTH
  full donor banks. They are not the image of the original source patch
  under a constructed regular transition. The original actual attaching
  center is not an acceptable substitute; 01B already excludes it.
- A coordinate germ near the moved center and agreement at two additional
  points do not establish an entire wall strip. The actual counterexample
  to the separated-three-site affine upgrade in 01F is decisive for that
  shortcut. A legitimate construction must control the transition
  continuously and the full normal fibers, and preserve the exterior
  collar and every uncut partner.
- The absorbed donor receiver in 02G and capped/fixed exterior annuli in
  02H still need the same full attachingRegion equality from each excised
  finger flank, with open seam neighborhoods, no unintended intersections
  with retained source carriers, the other receivers/tubes and top caps,
  and the branch body/cap diameter budgets. Their independent end
  descriptions are not a glued handle.
- The same positive branch family must satisfy inter-branch body
  disjointness, open-cap-vs-body avoidance and avoidance of all original
  zero-selection open cores. Upon obtaining this, 03H and 03G handle the
  rest (including all empty branches without any finite-global-index
  assumption), and the compiled SwRootWire_04 endpoint does the remaining
  downstream work.

**Fourth-pass final audit:** 7 additional verified modules, 26 additional
printed declarations. Across the complete exclusive Ultra prefix now:
27 source modules, 102 printed declarations, every target trace's kernel
dependency list exactly `[propext, Classical.choice, Quot.sound]`, every
target trace's warning/error count zero, all compiled artifacts present
and at least as recent as their sources, zero matches for proof-escape
tokens in the source scan, and no Core imports of Final. Existing
dependency replay warnings remain outside the allowed write scope.

No frozen or sibling source file was edited by this lane. The source
of the frozen Final endpoint still references its pending slots; it
was not edited or certified as an unconditional theorem. No declaration
named `cdxSolUltra_enriched_v3b_supply_uncond` or
`cdxSolUltra_hP1A_v3_uncond` was created. Do not mark ROOT READY.


## Fifth endgame pass — full-strip germs, actual receiver envelope, core-only top-cap clearance

**Status: PARTIAL — unconditional closure NOT established.** The requested
unconditional declarations were not produced. This pass constructs nine
more compiled modules using only the exclusive Ultra-prefix source names.
It makes the positive-branch geometric interface more precise without
asserting that its hypotheses have been proved.

### Geometric advances

- **01H:** An anisotropic supported expansion inside a regular empty-band
  dock takes an arbitrarily small matched germ to a complete positive
  base disk of normalized radius 6/7, spanning tangential values
  ±3/2, with full ClosedD2 normal fibers scaled by 1/16. The
  diffeomorphism is localized in the dock and maps its support into itself.
- **01I:** Simultaneous instantiation on the original fixed selected
  punctures and actual two donor banks, with pairwise disjoint dock
  supports, the literal real-chart image formula, full B-wall membership
  equivalence, and both strict flank fibers outside the wall.
  This is a construction of the dock expansions, not transport of all
  original source disks into them.
- **01J:** A regular cap which already hits the center of a regular
  obstacle-clear dock now admits a same-boundary regular cap with
  the full-disc affine wall-strip formula on a positive source disk,
  including the orientation correction. Its carrier is contained in
  the old carrier union the dock; frames outside both the permitted
  source disk and physical dock remain fixed. It does not establish
  that another sheet misses the dock or that the remaining source
  transition annulus is clear.
- **02I:** For a fixed closed Stage-1-clear obstacle Z, existence of
  mutually disjoint kept-source frames avoiding Z is equivalent to the
  kept original cores avoiding Z. The proof constructs admissible
  simultaneous further thinning without altering the original cores
  or full attaching rims. The prior injection, local-finiteness,
  wall, neck and M1 clearances survive.
- **02J:** On actual spliced donor receivers, full-framed exterior
  annuli and capped donor banks, the joint receiver/tube/top-cap
  envelope is automatically closed and Stage-1-clear. Compatibility
  with retained original source frames reduces exactly to avoidance
  of this envelope by the original kept cores. This is a statement
  about the same actual physical carriers, not an inferred seam
  from equal centers or core circles.
- **03I:** The full normal donor envelope has absolute radial imbalance
  bounded by its positive offset. Using compactness of the actual
  model narrow shell (width 1/5120), there is a uniform positive
  cutoff for donors relative to any closed obstacle disjoint from the
  equal-radii part of that shell. Consequently both actual donor banks,
  including both full top-cap framings and finite double-point and
  foreign-donor guarantees, can be chosen disjoint from the entire
  original generic core union provided that union misses the balanced
  part of each corner's closed narrow shell. This displayed geometric
  gap is a sufficient condition and is **not** known on arbitrary
  prepared input. It is stronger than the earlier protection of
  finitely many crossing marks per compact corner; pointwise positive
  offset bounds alone do not supply a uniform bound for a compact
  continuum of obstacle points.
- **04A/04B:** Open top-cap clearance against foreign positive bodies and
  original zero-puncture cores can be obtained by simultaneous normal
  thinning. The individual positive stage and body carrier remain
  unchanged, open-cap carriers only shrink, and the full framed
  attaching data, original cap cores, finite double points, pairings
  and control-radius requirements are retained. The canonical
  foreign obstacle is closed without any global finiteness premise.
- **04C:** Exact supply-level equivalence:
  `CdxSolUltraPositiveCoreAvoidSupply ↔ CdxSolUltraPositiveOpenCapCoreSupply`.
  This replaces the external full top-cap carrier avoidance condition
  by open child-core avoidance of the canonical foreign obstacle.
  Positive branch existence, pairwise body separation and body
  avoidance of original zero-selection cores are still required.

### Kernel/build receipts

Each entry below records the final source and compiled object SHA-256,
and the actual target trace's normalized `#print axioms` output.
All builds used the mandated Lean 4.35.0
`zsh ../tmp/lean_slot_exec.sh env PATH=".../lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<module>`
wrapper. Each target compiled with zero target-module warnings/errors.
Existing dependency replay warnings are outside this lane's edit scope.

#### 01H_FullStripDockExpansion4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01H_FullStripDockExpansion4D.lean` (9649 bytes)
- Source SHA-256: `0ec63fb02c1f449dec0a9ce61ffca4a4a8876c47dca3ab0bbede2b33bcdb5059`
- Compiled .olean SHA-256: `c994f44faa828bbb0f6534e0b03b4479387cfe4dd0f02c6eca67d1b116933e8a`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_regular_dock_fullStrip_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 01I_ActualFullFiberStripDiffeos4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01I_ActualFullFiberStripDiffeos4D.lean` (7756 bytes)
- Source SHA-256: `b6e31d1d1d33721438c128b834b42a00c3277247db196692fde0042320907d74`
- Compiled .olean SHA-256: `f8c96c83029223b8eacb92b1f8493931585bf48063ab1c38dd39fd0a617cd16f`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_actual_selected_fullStrip_expansions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 01J_CapFullStripFromCenterHit4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01J_CapFullStripFromCenterHit4D.lean` (9909 bytes)
- Source SHA-256: `0d2c9036fe0e22f761d1bf98f1f58f82c554f939056349a44f7c44507d41192a`
- Compiled .olean SHA-256: `2ca056a6bc5aeea0d0cdfe51d8da6a803a9f7811d502373a2a90da5000073c7a`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_cap_fullStrip_of_center_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 02I_KeptSourcesClearClosedReceivers4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02I_KeptSourcesClearClosedReceivers4D.lean` (8556 bytes)
- Source SHA-256: `6e8164c7c7856fc9e114e07bec9dc9e2cacb8f38bdcb41b28b816ae576cf4924`
- Compiled .olean SHA-256: `46413c31916499fa22339efe2bacc98fce39edc4058cb47fd213efa557898445`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_keptSource_fullBody_clear_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 02J_ActualReceiverSourceCompatibility4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02J_ActualReceiverSourceCompatibility4D.lean` (8392 bytes)
- Source SHA-256: `2d4a333ecfd7a03747a10930598f86d541093e556e2964059387535620a0b8fb`
- Compiled .olean SHA-256: `31a2c721abfbdd78370c50c422b22f8f44ff751ca51c6efe74e2f70ea7a52294`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_actualReceiverTubeTopEnvelope_closed_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_actualReceiver_keptSource_iff_coreAvoid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 03I_UniformOriginalCoreDonorClear4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03I_UniformOriginalCoreDonorClear4D.lean` (13647 bytes)
- Source SHA-256: `35ea99babee923ee8e3e4e59acac01d1d74d6dfb3776e8364c82adde2d56651c`
- Compiled .olean SHA-256: `6b7acfde25b07011692d8eb32dce30c2a2271f0171ca95c91d11f5eca5ae61dd`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_fullDonor_imbalance_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_fullDonors_below_closed_balanced_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_cap_selected_donors_off_original_cores' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 04A_CoreOnlyPositiveTopCapClearance4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04A_CoreOnlyPositiveTopCapClearance4D.lean` (7443 bytes)
- Source SHA-256: `8eee4aae31592526c99656b05d6bdc7e189f0b2f8bfd167aea1dfcd549ffc03c`
- Compiled .olean SHA-256: `c2665f9659d5709dd3fd28eb7597325053240e28f3caef920e7b2b881adf661c`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_topCap_thin_clear_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_halfBranch_thin_topCaps_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 04B_SimultaneousPositiveCapCoreClearance4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04B_SimultaneousPositiveCapCoreClearance4D.lean` (10303 bytes)
- Source SHA-256: `3d219dcba1980099deada9a23034c0e937ad7e5fa9f25d1bfd71f89c5543e64a`
- Compiled .olean SHA-256: `0e61121c1f8f1cfb682cd991f9cbd957f7c4cc281281b059f2728efddaff771d`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_capCore_disj_of_openCore_and_attaching' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_positiveCapForeignObstacle_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_positiveBody_disj_foreignObstacle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_positiveBranches_topCapCoreClear_upgrade' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_controlledInvariant_of_positiveCapCoreClear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 04C_PositiveOpenCoreSupply4D

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04C_PositiveOpenCoreSupply4D.lean` (5794 bytes)
- Source SHA-256: `cc7a0bfd5560c01bb4ad479d70bf10c8470930d24cf8233cb2a99a2b88e050e8`
- Compiled .olean SHA-256: `3533828857423716d0ca12f044420e1e77904a90c5821471e1f49d86b3f67d2e`
- Target trace: zero warnings/errors.

```text
'Poincare4DModern.Core.cdxSolUltra_positiveCoreAvoidSupply_iff_openCapCoreSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_enriched_supply_of_positiveOpenCapCoreSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxSolUltra_hP1A_v3_of_positiveOpenCapCoreSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Exact surviving obligation and root status

The narrowed conditional endpoint is:

```lean
cdxSolUltra_enriched_supply_of_positiveOpenCapCoreSupply :
  CdxSolUltraPositiveOpenCapCoreSupply → SwRootWireEnrichedV3BControlledSupply

cdxSolUltra_hP1A_v3_of_positiveOpenCapCoreSupply :
  CdxSolUltraPositiveOpenCapCoreSupply → Poincare4DModern.Core.hP1A_v3
```

The explicit proposition on the left is not inhabited by these proofs.
In particular the three standard kernel dependencies on the implication
do not certify that its argument has been discharged.

The still-required construction on the fixed original G and Sel is:

1. Move each selected source disk into its corresponding full-width
   wall dock (both A- and B-partner cases, including self-hits) with
   complete source-local transition control. 01H/I install full strips
   from germs, and 01J proves the cap-level construction from a center
   hit, but the simultaneous transport into these same fresh docks
   and full annular/retained-sheet clearance remain unsupplied.
   The latest compiled CdxSolV3B_16 source-local push interface
   explicitly consumes core annular support avoidance (hAnn), rather
   than deriving it. Do not infer hAnn from center equality.
2. Preserve the whole outer collar and full-width clearance outside
   modeled wall patches; use the convex-patch exit result of 03 only
   after its geometric patch premises are met. The verified narrow
   framed-disk obstruction of CdxAstraV3B_02Y5 confirms the need to
   extend beyond the true contact segment, which the normalized
   strip in 01H/I does; it does not establish the transition.
3. Join each excised full framed flank to its exterior arm and
   receiving donor. The compiled CdxAstraV3B_02S3 proves that a
   sufficiently small germ at an assigned donor pole is trapped in
   the retained Stage-1 base: no cleared annulus can start at those
   small rims. A genuine cleared receiver radius above the pole
   obstruction and complete seams are necessary. 02I/J isolate
   retained-core avoidance of the actual closed receiver envelope;
   03I provides conditional all-core donor/cap protection, not
   unconditional exterior/finger avoidance. At Sub24Prot_04A L1119,
   the full-torus obstacle hypothesis is used on a point in the
   strict neck; a proposed weakening to strict-neck disjointness
   has not been implemented or checked. The current compiled
   factory cannot be invoked with the full original-core union
   (it contains Stage-1 attaching rim points).
4. Assemble the positive branch family with independent actual
   Stage-2 bodies, all seam and control-diameter fields, body
   separation and avoidance of original zero-selection cores.
   Both families of open top-cap cores must avoid the corresponding
   foreign obstacle; 04A/B then upgrade clearance to full framing.
   04C and 03H/03G construct the mixed family and hand off to the
   existing downstream root once these exact positive witnesses
   have been proved.

Newly verified sibling interfaces inspected in this pass include
SwAlphaBody_07 (actual A-side dock/push and conditional mixed
source-local assembly), Sub24_08D (conditional pole/flank join and
positive branch assembly), CdxAstraV3B_02S2/02S3 (actual framed
transferred flanks and small-pole-rim obstruction), CdxAstraV3B_02T3/02T5
(prescribed germs and obstacle-clear wall stretch),
CdxSolV3B_15 (static full segment rooms), and SwM1Donor_04 (actual
B-side pre-tip offset docking). Their supplied geometric hypotheses
have not been replaced by an unconditional producer. The latest
source/compiled interfaces were checked read-only; no sibling source
was edited by this lane.

The frozen `Final/Poincare4DTopological.lean` still contains its literal
three pending slots, and no compiled artifact for that exact final
theorem was found. The conditional one-pillar route in V15 remains
available, but neither `cdxSolUltra_enriched_v3b_supply_uncond` nor
`cdxSolUltra_hP1A_v3_uncond` exists as a proved declaration. Do not
mark ROOT READY.

### Fifth-pass final audit

- New modules: 9; new printed declarations: 19.
- Entire exclusive Ultra prefix: 36 source modules, 121 printed declarations.
- Every displayed dependency list equals `[propext, Classical.choice, Quot.sound]`.
- All target traces have zero warning/error events; all compiled objects
  were present and at least as recent as their sources at the audit.
- Zero proof-escape token matches in the source scan
  (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `sorryAx`);
  zero imports of Final in any Ultra Core source.
- Frozen source fingerprints at this audit:
  - `Final/Poincare4DTopological.lean`: `cc2d50a6e69551b002c8cd09a0a47b04012f310d03e3f06d74c9ac035b059d1c`
  - `Final/Frontier_Swarm_V15.lean`: `a55784ee04b5d3e1eec47d6a55f9928d884b82e74d19f8b8133990eab73663e6`
  - `SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D.lean`: `f1a9abd4176e26664a3c92166e78c24ea3f25b349d3547d74416fb0cba3e4eff`

**Unconditional closure is OPEN.** This is a verified partial-progress
receipt, not a claim of an unconditional proof of the 4D conjecture.
