# Frontier #5 Route (b) — Codex #3 resumed Level-4 / tower handoff

**Status (2026-12-06, 17:06 +08): PARTIAL, kernel-checked. Frontier #5 is not closed.**

The Level-4 local resolver, a genuine common smooth chart graft for the fourth
level, the fixed-collar consumer, and final globally separated controlled rooms
are compiled. There is now an exact conditional implication to the unchanged
`P1BSeparatedGeometricTowerAssemblyV3_v2` and thence the unchanged `hP1B_v3`.
The remaining geometric producer is explicitly typed in the acceptance file;
there is no proof of it from the V2 inputs yet.

## 1. Rebuild and integrity evidence

All builds were single-target invocations of
`zsh coord_lead/W2/P1B/build-direct.sh <path>.lean`. No global `lake build` or
`lake clean`. The expanded ownership note was used for `OAI_SwarmTower_*` and
`Accept/Swarm_P1B_Tower.lean`. No edit was made to `OAI_SwarmSep_*`, Step1/Stage4
swarm peers, vendor, lakefile, or frozen interfaces. The earlier `Gauge4D`
artifact remains untouched.

Fresh successful builds (bytes at `Poincare4DModern/Accept/.direct/Poincare4DModern/...`):

| Target | .olean bytes | Local time | Warnings/errors |
|---|---:|---|---|
| Core/OAI_SwarmP1B_Level4DualResolve4D | 1,553,592 | 16:45:26 | 0/0 |
| Core/OAI_SwarmP1B_Level4Separation4D | 827,832 | 16:45:49 | 0/0 |
| Core/OAI_SwarmTower_CapCollarExtend4D | 11,192,408 | 16:48:56 | 0/0 |
| Core/OAI_SwarmTower_StandardBodyTower4D | 6,853,592 | 16:49:27 | 0/0 |
| Core/OAI_SwarmTower_KinkyOutlet4D | 1,061,264 | 17:04:03 | 0/0 |
| Core/OAI_SwarmTower_Level4Graft4D (new) | 785,048 | 17:01:50 | 0/0 |
| Core/OAI_SwarmTower_RouteB4D (new) | 2,739,712 | 17:05:47 | 0/0 |
| Accept/Swarm_P1B_Tower (new) | 400,576 | 17:05:59 | 0/0 |

Inherited already-built `Stage2CollarGlue4D.olean` (14,867,712 bytes),
`DualExterior4D.olean` (315,168 bytes), and `Level4Gauge4D.olean` (323,552 bytes)
were imported and audited, not rebuilt. CapCollarExtend and StandardBodyTower
built from their handed-over sources without source changes. The sole repair
of the interrupted Level4DualResolve edit was the orientation of `he u` in the
block-transition homotopy comparison (`congrNear` expects new-to-old equality).

**Full theorem audit:** `Accept/Swarm_P1B_Tower.lean` enumerates every exported
`theorem` and `lemma` in the three owned Level-4 modules and all seven owned
tower modules, plus its two acceptance theorems. The final acceptance build
printed **215 distinct theorem dependency lists**, each exactly
`[propext, Classical.choice, Quot.sound]`; zero warnings, errors, or `sorryAx`.
There is no `sorry`, `admit`, custom `axiom`, or anonymous instance declaration
in new/edited source (mentions in inherited documentation comments are not
commands). The final build itself is reproducible with:

```sh
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/Swarm_P1B_Tower.lean
```

## 2. What the Level-4 engine actually proves

`OAI_SwarmP1B_Level4DualResolve4D`:

- `swarm_level4_local_resolution_family`: simultaneous replacement in disjoint
  chart rooms; replacement annuli and local meridional disks are injective;
  cap/surface intersections are precisely the corresponding rims; unchanged
  carrier off the surgery rooms.
- `SwarmLevel4SlitCharts.exists_small_scale` and `.exists_embedded_resolution`:
  compact exterior, finite sites, a common small positive scale, one compact
  continuous embedding after resolution, fixed exterior germs, disjoint
  embedded local first caps. The source/ambient slit charts and exterior
  injectivity are input geometry; this is topological gluing, not a proof of
  smoothness of arbitrary manifold gluing.
- `swarm_level4_dual_surgeryRoom`, `_dual_double_avoids_root`,
  `_dual_preserves_hit`, `_exists_puncturedDual`: for the actual V2 `E`, use
  local finiteness of cap frames and the singleton transverse root hit to
  get arbitrarily restricted open surgery room, disjoint from E and the
  obstacle. The unchanged-carrier lemma retains the actual singleton hit.
  The punctured dual is an actual regular framed latitude cap, avoiding E,
  the root core, obstacle, and every relevant protected body as in the
  original latitude producer.
- `swarm_level4_cancel_actual_transition` and
  `swarm_level4_cancel_manifold_collar_transition`: relative normal-plane
  transition law for two thickenings of the same base, cancellation on a
  chosen second generator by a smooth gauge with the existing germs fixed;
  entire normal disk carrier unchanged. No spin assumption. The fresh
  `swarm_level4_hasNullFrameLoop_of_blockTransition` proves the implication
  from a contracted rank-two transition to the **full** null-frame-loop
  condition, given the stated block relation with a reference null frame.

`OAI_SwarmP1B_Level4Separation4D`:

- `swarm_level4_resolve_outlet`: from a genuine regular balanced triple-free
  framed manifold disk with exact outlet collar germ, use A8 to produce
  `SwarmLevel4StageChart` with a smooth injective open chart, partially capped
  model stage, exact double-point count, model/manifold containment and
  boundary-germ agreement.
- `swarm_level4_separatedStages`: from locally finite pairwise-disjoint
  **compact cores**, obtain pairwise-disjoint full chart rooms, controlled
  diameter and obstacle/old-body exclusion. Does not produce the starting
  disjoint cores. `swarm_level4_stage_freeOutlet` certifies untwisted second
  outlets and OAI full-frame null loops of the resulting stage.

## 3. Tower-side progress and the new actual connection

Inherited `Stage2CollarGlue4D` and `CapCollarExtend4D` give actual local
intrinsic atlas transport and smooth torus-to-cap collar extension, with
regular framed cap, sign and double-point count preservation. `KinkyOutlet4D`
uses the latter in A8 local attachment; its V2 theorem extracts transverse
and triple-free cap geometry from E. `StandardBodyTower4D` now has a fresh
successful build: it realizes **any finite positive-genus tree** as a
normalized uncapped Euclidean model tower with admissibility, exact site
matching, and pairwise-disjoint available outlet disk boxes. It is a model
construction, not by itself a realization of that tower in the given M.

### NEW: `Core/OAI_SwarmTower_Level4Graft4D.lean`

`exists_swarm_level4_graft_chart` generalizes the finite A8 chart gluing
construction to a literal fourth-level graft:

1. Input is an admissible `[.uncapped,.uncapped,.partiallyCapped]` tower with
   its smooth manifold chart, a compact guard L, and the local actual
   `SwarmLevel4StageChart`s.
2. Attach each new stage with its terminal outlets and apply
   `Tower.DisjointExtensions.admissible_graft` and `Tower.depth_graft`.
3. Shrink chart patches using the actual attaching germs and compact
   complements, glue the maps on their open overlap, prove regularity and
   injectivity on the **entire compact grafted support plus L**, then invoke
   `exists_open_diffeo_of_compact_injOn` via the Euc4 equivalence.
4. Produces one common smooth chart with the literal `Tower.cappingPattern`,
   exact equality of the old and new root attaching boundary (not merely the
   germ), exact support and interior-support union formulas, agreement on
   all child supports, and unchanged old chart germs at every point of the
   old support and L.

No premise asserts an ambient Euclidean chart of the second-layer fillers.

### NEW: `Core/OAI_SwarmTower_RouteB4D.lean`

- `SwarmRouteBLocalPreparation` is the precise local remaining geometric
  packet (actual 3-level map plus guard, fixed product collar, regular
  balanced framed **disks**, separated model/interior manifold rooms).
  No fourth-level stages or fourth-level chart are given as inputs.
- `swarm_inward_neighborhood_avoiding` constructs an inward open domain
  excluding a prescribed closed obstacle using the tower boundary model.
- `SwarmRouteBLocalPreparation.near_clear` derives inward clearance of the
  closed collar half from product coordinates and collar injectivity.
- `SwarmRouteBLocalPreparation.exists_inward_fixedCollar` invokes the
  Level-4 manifold resolver on every actual free outlet disk, then the
  new common graft, then the inward-neighborhood result. Produces the
  **actual** `OAIInwardTowerChart M` and `OAIWhitneyFixedCollar b A oldInner C`
  used by the frozen Route (b) interface.
- `.carrier_compact`, `.carrier_sub`, `.restrictRoom`, and
  `swarm_routeB_assembly_of_prepared_carriers`: shrink the actual compact
  input carriers to separated locally finite rooms preserving the entire
  collar and original/child chart containment. Initially given rooms need
  not be disjoint. Exact final control radius and complement containment
  follow by monotonicity. This works for arbitrary locally finite index sets,
  not only finite families.
- `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_v2_ST`:
  V2 adaptation of the A8 three-level producer. Uses the actual E and
  `N_sep`, not the false first version with caps confined to `N₀`. Still
  requires the actual body chart and cap collar matching.
- `exists_secondLayer_controlledFills_v2_ST` and
  `exists_secondLayer_controlledFills_of_threeLevel_v2_ST`: for the actual
  V2 chart's terminal outlet circles, produce continuous controlled disk
  fills in `OG.obstacleWExtᶜ`, each with `η_fill` control and common
  `ε_T` control together with `N_sep k`, at the given radius inequalities.
  These are continuous fillings, not yet relative immersed/disjoint ones.
- `swarm_level4_resolve_puncturedDual_ST`: selects the actual regular latitude
  cap of Q from the earlier producer and **smoothly** resolves it into an A8
  partially capped embedded surface inside any open neighborhood of the
  original dual core, avoiding the root, E and obstacle. Requires transversality,
  triple-freeness and balance of the punctured dual maps explicitly (`hGeneric`);
  preserves the actual latitude attaching germ and exact kink count. This is
  a punctured dual, not the entire closed resolved dual or the disk attached
  to an arbitrary Level-3 outlet.
- `swarm_level4_secondGauge_cancels_all_frames`: one smooth circle-valued
  gauge simultaneously cancels all oriented invertible rank-two transition
  loops on the finite set of second generators, fixes base and all first
  generator germs. Constructed by finite induction and the earlier
  localization (no ambient spin or chart assumption).

### NEW: `Accept/Swarm_P1B_Tower.lean`

The compiled residual `P1BSeparatedGeometricTowerPreparationV3_v2_ST` retains
**every frozen V2 input** and asks for locally finite controlled open rooms
Ω and local packets with pairwise-disjoint **compact** packet carriers. The
proved consumer is:

```lean
theorem P1BSeparatedGeometricTowerAssemblyV3_v2_of_preparation_ST
    (hPrep : P1BSeparatedGeometricTowerPreparationV3_v2_ST) :
    P1BSeparatedGeometricTowerAssemblyV3_v2
```

Its proof calls `swarm_routeB_assembly_of_prepared_carriers`, which uses the
actual manifold-side resolver and graft. The acceptance then also proves
`swarm_p1b_tower_of_preparation_ST` from the repaired Frontier #4 and this
preparation. No exact unconditional frontier proof was asserted.

## 4. Remaining seam — do not mark Frontier #5 green

The acceptance residual is now the actionable boundary. To close it:

1. **Actual body model / fixed collar preparation:** instantiate the normalized
   standard body tree with the actual G_W wrapped by the intrinsic Stage-2
   atlas transport. Glue all manifold body charts, ensure the torus seam cap
   germs agree with the third-stage attachments, retain a compact product
   collar guard and the old-inner collar placement. The local atlas and
   Euclidean model box constructors are proved; the actual global body
   realization is not automatically supplied by them.
2. **Actual second-layer cores:** the V2 continuous controlled fills are
   available. Relative smooth regularization, push-down across E.cap and
   Stage 2/1, tubing guided by the actual punctured dual / parallel meridian
   witnesses, simultaneous cross-index clearance, finite transverse double
   points with no triples and algebraic balance need the geometric producer.
   In particular the continuous disk theorem is not a proof of core
   separation; pairwise-disjoint compact packet carriers are still required.
3. **Normal Euler identification:** `Q.dual` is a regular framed sphere, but
   its frozen handoff does not assert transverse double points, no triples
   or algebraic balance. Its punctured resolution theorem is conditional on
   those actual properties. For the closed resolved dual, a genuine smooth
   global source/slit chart realization retaining the transverse root hit is
   still needed. Also, the normal plane of the child disk is generally not the
   parent's normal plane: the block transition must be identified from the
   actual outlet collar geometry. The gauge theorem cancels arbitrary oriented
   rank-two loops (including odd winding); it does not on its own establish
   that twisting a parent normal framing changes the child's relative Euler
   number by the intended integer. `HasNullFrameLoop` is a full ambient frame
   condition, not an equivalent integer Euler-zero test. The proved implication
   conditional on the block comparison is valid; the converse is not used.

These are genuine unresolved geometry obligations, not elaboration errors,
missing imports, or hidden axioms. The unconditional exact
`P1BSeparatedGeometricTowerAssemblyV3_v2` remains OPEN. Do not claim the
closed-sphere smooth resolution, the attached Level-4 framing identification,
or the final all-indices separation has been proved solely from V2.


## 5. Independent resumed v3 producer progress — 2026-12-06

**Status: PARTIAL, kernel-checked; Frontier #5 remains OPEN.** The exact
acceptance residual is still
`P1BSeparatedGeometricTowerPreparationV3_v2_ST`. The existing acceptance
module and its 215-audit .olean were left unchanged because no unconditional
discharge of the entire residual has yet been proved.

### Cache and ownership

At restart the stipulated BodyRealization (420,360 bytes) was already hot.
Both Body sources were checked first. The first direct BodyStages build
failed with elaboration errors. An identical external Codex #3 CLI task was
already active and writing BodyStages (latest observed source: 122,574
bytes, 17:43:19), so this independent worker avoided overlapping source
edits and built distinct new modules. The later direct check of the then
latest BodyStages source still failed (100-error limit, unresolved
placeholders in the main realization proof); there was no verified
BodyStages .olean at this checkpoint. All eleven inherited tower/level-4
objects (including BodyRealization) retain their original sizes and
timestamps. No global build, clean, frozen/interface edit, or peer-module
edit was made.

Five fresh direct-overlay modules:

| Core module | .olean bytes | Exported theorem audits | Warnings/errors |
|---|---:|---:|---:|
| OAI_SwarmTower_FixedCollarReindex4D | 1,527,616 | 13 | 0/0 |
| OAI_SwarmTower_OutletEulerTransition4D | 411,416 | 11 | 0/0 |
| OAI_SwarmTower_DualPatchRoom4D | 456,440 | 4 | 0/0 |
| OAI_SwarmTower_DualLatitudeGeneric4D | 1,516,768 | 3 | 0/0 |
| OAI_SwarmTower_Level4CoreCollar4D | 1,306,472 | 3 | 0/0 |

All **34** new theorem audits were printed from successful final
single-target builds and are exactly
`[propext, Classical.choice, Quot.sound]`. The new sources have no
`sorry`, `admit`, custom `axiom`, anonymous `instance` commands, or
warnings. Their own audit commands cover every exported theorem.

### 5.1 Part 1: exact fixed collar and puncture margin

`OAI_SwarmTower_FixedCollarReindex4D`:

- `swarm_fixedCollar_oldInnerClosed_sub_body` proves that the entire closed
  inner half of the old collar, **including full normal fibers**, lies
  in the original body using the actual `Q.diskReparam`, not an identity
  reparametrization assumption.
- `swarm_fixedCollar_oldInlet_int` and
  `swarm_fixedCollar_exists_extended_inner_room` use compactness of the
  full radius-1/4 inlet and the frozen W-neighborhood to extend inward
  by a uniform positive δ, with the extended closed product annulus
  still in W and N₀.
- The strictly increasing continuous radial coordinate map
  `swarmFixedCollarRadius` is affine near the new seam and maps the far
  interval [3/4,1] **exactly** onto the old interval [1/4,1/2].
  `swarmFixedCollarCoord_interior_image` proves the literal open annulus
  image formula with the whole open normal disk.
- `swarm_fixedCollar_punctures_inside_new_root` gives a common strict
  radial margin below 1/2 for the preimages of all closed puncture disks.
- `swarm_fixedCollar_exists_reindexed` constructs a genuine
  `OuterWhitneyCollar4D b (OG.b_W k)` entirely in N₀ using the frozen
  smooth extension, W and continuous inverse, with open interior image,
  exact outer and inner boundary maps, and the whole actual old
  inner-open collar contained in the far part of the new collar. The
  δ is chosen so all actual puncture preimages lie below 1/2−2δ.

This **eliminates the geometric production of the reindexed fixed
collar and the old-inner-far inclusion**, but not its common-chart
product guard. In particular OG.outerCollar has outer boundary
`b_W_K`, not `b_W`; simply reusing it would not type-check the fixed
collar for Route (b). The new inner boundary is a different inward seam.
The root of the actual tower must still be re-realized at that seam, and
the local W-product coordinates must be glued to the intrinsic body and
cap charts. The new collar result alone is not a three-level assembly.

### 5.2 Part 2: true child-frame transition and patch-relative dual room

`OAI_SwarmTower_OutletEulerTransition4D`:

- `swarm_outlet_rotateNormal_differential`,
  `swarm_outlet_child_rotation`, and `swarm_outlet_chart_twist_exact`
  compute the **literal child-domain** twist derivative
  `1.prodMap (planeRotation (a u))`, preserve the entire zero slice,
  and identify the child twist in the actual `HandleSites.outletChart`.
- `swarm_outlet_parent_normal_on_child_core`,
  `swarm_outlet_parent_halfturn_changes_child_core`, and
  `swarm_outlet_parentGauge_ray_iff` expose a necessary correction to
  the proposed direct use of a parent gauge. In actual OAI coordinates
  the child radial direction uses a **real parent-normal** coordinate.
  Along every nonseam positive radial ray, a parent-plane gauge fixes
  that child core point iff its value on the underlying generator is
  1. Thus a nontrivial parent normal gauge does not in general preserve
  the child's fixed core collar, and is not its normal-block twist.
- `swarm_outlet_child_transition_blocks` identifies the rank-two
  relative transition of two actual child thickenings with the
  lower-right block of their full inverse-differential transition;
  agreement on the child core forces the first block to be identity.
- `swarm_outlet_child_nullFrame_of_transition` accommodates tangential
  shear (no assumed block-diagonal equality), and upgrades a contraction
  of the rank-two transition to the null full-frame condition.
- `swarm_outlet_child_transition_twist` gives the exact right-multiplication
  law. `swarm_outlet_child_cancel_oriented_transition` constructs the
  smooth child twist supported on any chosen nonempty open arc,
  contracts the oriented rank-two transition, and obtains
  `HasNullFrameLoop` against a null reference frame.
  `swarm_outlet_child_nullFrame` separately produces a null full loop
  for any regular model collar by a genuine child normal rotation.

The corrected statement is **a collar theorem**, not an extension of
a nonzero-degree twist over the whole disk preserving its original
normal framing; nor does it assert equality of the entire previously
prescribed attaching germ. No integer Euler-zero equivalence for
`HasNullFrameLoop` is assumed.

`OAI_SwarmTower_DualPatchRoom4D`:

- `swarm_dual_frame_mem_body_iff_patch`,
  `swarm_dual_frame_patch_unique` and
  `swarm_dual_frame_double_off_body` prove that the full frozen product
  patch is globally isolated from every other dual framing sheet.
  Every full-frame self-double point is outside the entire old body.
- `swarm_dual_fullExterior_surgeryRoom` constructs an open room
  containing exactly the exterior dual parameters (for the original
  framing), avoiding all old bodies, old and separated V2 cap frames,
  every protected collar and the extended obstacle.

`OAI_SwarmTower_DualLatitudeGeneric4D`:

- `swarm_latitude_exists_generic_cap` invokes the compiled relative
  transverse-cap perturbation, one-label triple-free family, and
  core-fixed strict normal thinning. It keeps the full attaching map
  and regular framed cap in any specified open neighborhood of its
  prior carrier.
- `swarm_dual_exists_genericLatitude` instantiates this on the actual
  regular latitude of Q, retaining its exact latitude attaching map,
  with transverse finite double points and no triples, root-core,
  higher-stage, foreign-body, old/V2 cap-frame, old-collar and obstacle
  avoidance, inside the original controlled neighborhood.

The last theorem is **not** a global smooth generic closed dual
perturbation fixed on the entire product patch. It also does not assert
algebraic balance. The existing punctured-dual A8 consumer still needs
balance and the appropriate collar germ; adding local signed kinks
without proving compatibility with the full prescribed framing would
not justify deleting those fields.

### 5.3 Part 3: actual relative regularized Level-4 cores

`OAI_SwarmTower_Level4CoreCollar4D`:

- `swarm_level4_fill_inner_circle` gives exact continuous annular
  pasting: from the frozen outer-circle fill and collar track, produce
  the inner-circle fill with carrier confined to their union.
- `swarm_level4_relative_generic_core_of_outer_fill` applies the
  compiled relative smooth approximation and transversality engine
  with the specified literal inward core collar retained.
- `swarm_level4_actual_relative_cores_of_threeLevel` derives all needed
  collar data directly from an actual `A8ThreeLevelCollaredChart` and
  the V2 controlled-fill producer. Every terminal has a smooth regular
  immersed disk with the *actual* terminal zero-slice collar fixed,
  finite self-transverse double points all in the open disk, obstacle
  avoidance, and ε_T control. No abstract collar regularity hypothesis
  is added to this theorem.

This solves the **initial relative core smoothing** subproblem given
the actual three-level chart. It is not yet the full-framed,
triple-free balanced and mutually separated family of second-layer
disks. The remaining push-down and tubing producer must give full
root/body/cap clearances, compare and extend the true child framing,
establish signed balance, and separate all carriers locally finitely.

### 5.4 Exact residual status

No unconditional proof of `P1BSeparatedGeometricTowerAssemblyV3_v2`
has been produced. The five modules are independently reusable and
strictly standard-axiom-only; acceptance was not modified to pretend
that the newly proved subproblems discharge all local-packet fields.
Remaining: the re-rooted actual 2/3-level body chart with its common
compact collar guard; generic **closed** dual resolution relative to
the product patch and normal balance; and full-framed balanced
body/cap-clear pairwise-separated Level-4 disks and compact packet
carriers. The previous 215-audit acceptance theorem remains conditional.

## 6. Late body realization recovery and exact level-three gluing (18:40 +08)

The body realization has now been kernel-checked in a separate recovery
module so that the identical in-progress CLI worker's original source
is not overwritten. Import **OAI_SwarmTower_BodyStagesRecovery4D**
instead of OAI_SwarmTower_BodyStages4D; the declarations intentionally
have the same names and the two modules must not be imported together.
The original source remains unchanged by this worker. Its failure was
not solved just by increasing elaboration limits: the actual repair
made the two directions' subtype maps and continuity witnesses of the
final inverse homeomorphism explicit. The successful recovery establishes
the complete theorem `exists_bodyStagesChart_ST` for **every** actual
height-two grope in an arbitrary open neighborhood of its body, realizing
the standard exact genus tree as a single smooth manifold-side chart,
matching the actual intrinsic Stage-2 atlas germs, and retaining the
scaled-width incoming product collar and disjoint model outlet disks.
This is a genuine global two-level manifold body realization, not just
the normalized Euclidean model.

Three additional direct-overlay modules, all successful, warning-free:

| Core module | .olean bytes | Exported theorem audits |
|---|---:|---:|
| OAI_SwarmTower_BodyStagesRecovery4D | 6,911,360 | 13 |
| OAI_SwarmTower_Level3Graft4D | 828,272 | 1 |
| OAI_SwarmTower_ThreeLevelActual4D | 3,820,696 | 5 |

**Final independent v3 audit total: 53 declarations across eight new
compiled modules** (34 in §5 plus 19 here), all exactly
`[propext, Classical.choice, Quot.sound]`, no warnings or errors,
no new `sorry`, `admit`, custom axioms, or anonymous instances.

- `exists_swarm_level3_graft_chart_ST` specializes the already
  verified actual fourth-level graft proof to a two-level old tower
  and a partially capped third level, with explicit bijective
  differential and smooth inverse in its output.
- `swarm_actual_stage3_extended_cap` actually invokes the torus
  collar extension on each original separated cap of E, with the
  recovered body's *exact* outgoing germ. The disk is regular,
  triple-free, balanced, has precisely the original double-point
  count and the classified core image in the original cap interior
  or far nonzero-normal torus collar.
- `swarm_actual_stage3_extended_cap_family` assembles these on **every
  terminal of the recovered body**, with literal cap-index agreement,
  exact counts and whole core contained in N_sep. Neither regularity
  nor the cap attachment germ nor balance is an input anymore.
- `swarm_actual_threeLevel_of_extended_core_separation` now constructs
  the actual global admissible three-level chart with all local A8
  stage charts, original attaching boundary, compact guard retained
  with unchanged chart germs, forward/inverse smoothness and
  bijective differential. Its remaining premises are explicit:
  the guard must lie in the recovered model domain outside the
  model outlet interiors, the extended cores must lie in the chosen
  open room (with open core in Ω_int), and those extended open core
  images must miss the **actual** model body image plus guard and
  be disjoint from the closures of the other extended open cores.

These premises are the remaining actual attachment-room separation
and fixed-product-guard seam, not a new assumption of an arbitrary
three-level chart. The old full-thickening/core distinction is
essential: the cap extensions pass through old torus **thickenings**,
so E.cap_open_body alone is not a proof of the required disjointness
for the extended caps. The recovered intrinsic Stage-2 atlas result
does not retain a sufficiently precise classification of its base
zero-section images to conclude that separation directly. A
strengthened choice of the intrinsic upper atlas, or an independent
collar path-separation theorem, is needed. Likewise the new reindexed
fixed collar from §5.1 needs the *re-rooted* rather than original
attaching chart, and an exact full-width product guard at that seam.

**Frontier #5 is still OPEN.** The frozen acceptance proposition
and its conditional consumer remain unchanged. The new verified
two-level realization and all-terminal cap packets are genuine
progress toward Item 1; the remaining assumptions of the
three-level consumer above are not asserted unconditionally.

## 7. Wave 4: unconditional geometric Item 1, actual Level-4 core handoff, and exact dual-framing obstruction (20:44 +08)

**Status:** Both the extended-cap separation and the actual re-rooted
three-level chart (geometric Item 1) are now proved, relative to the
unchanged frozen input hypotheses. The initial relative Level-4 cores
are also proved on this actual chart. The final full-framed, balanced,
proper, mutually separated Level-4 disks and compact packet-carrier
separation remain open. A balanced generic **closed** dual resolution
relative to the entire prescribed product patch is not proved. There
is a verified obstruction to the proposed additive local-kink repair
(§7.4); it is not a no-go result for all geometric constructions.

### 7.1 Seam 1: actual model-body and cross-terminal separation

The 18:50 direct object `OAI_SwarmTower_ExtendedCapSep4D.olean`
is unchanged. The additional modules build on it as follows.

* `OAI_SwarmTower_RerootedThreeLevel4D`: terminal sectors are subsets
  of the correct torus thickening; closed sectors are compact, and
  distinct strict sectors miss the other's closed sector. The actual
  extended cap core is contained in the original open cap framing
  or the corresponding strict terminal sector. The signed cap family
  retains the exact attachment, balance, regularity and triple-freeness.
  `swarm_actual_stage3_signed_cap_family_separated` gives the actual
  cross-terminal closure avoidance using disjoint full cap framings.
* `OAI_SwarmTower_UpperAtlasSector4D` and
  `OAI_SwarmTower_BodySector4D`: choose the intrinsic Stage-2 atlas
  with the sector-sensitive image condition, and recover the actual
  two-level body chart with each strict cap sector disjoint from its
  entire model-body image. Import the independently built
  `OAI_SwarmTower_BodyStagesRecovery4D`, not the old competing source.
* `OAI_SwarmTower_GenericStage3_4D`:
  `swarm_exists_generic_actual_threeLevel` uses those atlas properties,
  the exact compact incoming guard, and the signed cap classification.
  The original cap portion misses the model body and guard by the cap
  open-body disjointness; the collar-extended portion misses the model
  body by the new sector classification, and misses the guard because
  that guard sits on the root stage. All off-diagonal core/closure
  disjointness is established before invoking the controlled Level-3
  graft. The guard lies in the actual recovered model domain outside
  the model outlet interiors, as required by that graft. No assumed
  extended-core separation remains in this existence theorem.
  `OAI_SwarmTower_ActualThreeLevelControlled4D` includes the
  corresponding original-root special case; the final result below
  really re-roots instead of substituting the original attaching chart.

### 7.2 Seam 2: actual chart and full fixed-product guard

Import **`Poincare4DModern.Core.OAI_SwarmTower_RerootedActualChart4D`**.

`swarm_exists_actual_rerooted_threeLevel E hGW hGW_int hN₀_disj hPair k`
proves `Nonempty (SwarmActualRerootedThreeLevel_ST N₀ N_sep k)`.
Its input hypotheses are the already frozen V2 handoff conditions,
not an abstract two/three-level chart or a collar/guard premise.
The structure exports:

* an admissible actual tower with levels
  `[.uncapped,.uncapped,.partiallyCapped]`;
* simultaneous ambient/model open chart domain, honest homeomorphism,
  smooth map and smooth inverse, injectivity and bijective differential;
* compact guard L with support ∪ L inside the model domain and
  chart image in `interior (N_sep k) ∩ OG.obstacleWExtᶜ`;
* the actual smooth re-rooted fixed collar, its closed range in N₀,
  and `old_inner_far` retaining the old entire inner-open collar
  in the far half (base radius in [3/4,1), normal radius < 1);
* a product equality for **every** full-width normal parameter of
  the new collar in the strip `t₀ ≤ ‖p.base‖ ≤ 1/2`,
  with `t₀ < 1/2`, positive model normal scale R, and the model
  point in L; and
* the actual interior tower support disjoint from the new closed
  outer half, with controlled terminal boundary supports.

The new root is cut inwards with puncture preimages below the seam,
using `ExactRootCollar4D`, `RerootedCarrier4D`,
`RootCompression4D`, `RerootedStage4D`, and
`RerootedHeight2_4D`. The recovered stage uses a compressed smooth
root parametrization while literally retaining the old upper stages
and reindexing their cap maps. `FullGuardCollar4D` and
`RimGuard4D` match the new seam normal scale to the actual recovered
chart. The physical width near the new seam may be smaller than
the original normal width; the radial normal scaling is restored
to one before the far half, so the original entire inner-open
collar is preserved, not merely a thinned zero slice. The
product equality covers the whole normal disk of the new collar,
not just a smaller subset of its parameters.

**AGY #9 / L4 handoff**: import
`Poincare4DModern.Core.OAI_SwarmTower_RerootedLevel4_4D`.

`swarm_exists_actual_rerooted_threeLevel_with_level4_cores`
proves the existence of the above actual chart T and, simultaneously
at every terminal, a controlled smooth regular immersed disk with the
exact terminal core collar, avoiding obstacleWExt, finite transverse
self-double points all in the open disk. It uses the generalized
consumer `swarm_level4_actual_relative_cores_of_controlled_chart`
(in `Level4FromActual4D`), which is also directly usable at a
specified T with its `openW`, `base_sub`, `smooth`, `regular`,
`injective`, and `terminal_sub` fields and the frozen scale
inequalities. This is initial relative smoothing, not a claim of
full framing, signed balance, triple-freeness or mutual separation
of the Level-4 family. No peer-owned file was changed.

### 7.3 Acceptance residual: remove Item 1 and correct the seam-room topology

There is a separate exact problem with the previous reduction, not
with the frozen target. `OAI_SwarmTower_SeamRoomObstruction4D`
proves every old seam point is in the closure of its outward half.
Under the frozen `hN₀_outer` condition, no ambient-open allowed set
can contain that point. In particular
`swarm_open_preparation_room_impossible` proves that the old
`SwarmRouteBLocalPreparation.openA` plus the full collar in A and
the allowed-set condition are incompatible at any nonempty index.
This does not imply the frozen V2 assembly is impossible: its A
need not be ambient open.

In `SeamRelativeAssembly4D` the compact final carriers are
separated by large ambient-open rooms; the room for the open chart
and disk cores is intersected with the allowed chart/disk room,
and the compact collar is then adjoined separately. The resulting
sets A are pairwise disjoint, controlled, allowed and contain their
respective open tower chart images and whole fixed collars.
The theorem `swarm_routeB_assembly_of_seamRelative_carriers`
establishes exactly the frozen output.

`Level4OnlyPreparation4D` introduces
`SwarmRouteBLevel4Only_ST`, parameterized by the proved actual chart,
with only Level-4 framing, separation, open chart/disk room, and
scale data. The acceptance residual
`P1BSeparatedGeometricTowerPreparationV3_v2_ST` now chooses T by
`Classical.choice (swarm_exists_actual_rerooted_threeLevel ... k)`;
it does not ask for Item 1. It asks for the above Level-4 data on
that T and the remaining controlled, locally finite, pairwise
separated compact packets. The room Ω is ambient open around the
chart/disk cores, with allowedness and control on
Ω ∪ range collar.collarMap (not a demand that the collar lie inside
Ω at the old seam). The existing frozen input list and final
`P1BSeparatedGeometricTowerAssemblyV3_v2` are unchanged.
The rebuilt consumers
`P1BSeparatedGeometricTowerAssemblyV3_v2_of_preparation_ST` and
`swarm_p1b_tower_of_preparation_ST` are still conditional on this
genuine Level-4 residual (and Frontier #4 for the latter). Existing
peer proofs for the older ambient-open-room contract should use the
new seam-relative interface rather than assume the old impossible room.

### 7.4 Seam 3: verified boundary-framing obstruction, not a balanced closed-dual producer

The earlier full-product-patch isolation/surgery-room and generic
latitude theorems are retained. The actual V3 fresh dual Q is
not assumed to have algebraically zero self-intersection sum
(the original input P has separate signed-triviality data for
its own dual family, not for Q).

The concrete vendor `OAIBridge.multiKinkFramed σ` fixes all
outer zero-slice points regardless of signs. On the full outer
normal fibers its rotation is `circlePow (2 * boolSignSum σ)`.
`BalancedDual4D` proves:

* `swarm_multiKink_boundary_fixed_iff` and
  `swarm_multiKink_full_outer_fixed_iff`: literal full prescribed
  boundary/outer framing identity holds iff the signed kink sum
  is zero. Even winding is **not** equality of normal framing.
* `swarm_multiKink_no_nonzero_additive_balance`: if adding those
  kinks changes a preexisting signed count d to
  d + boolSignSum σ = 0 while fixing the whole indicated boundary
  framing, then d was already zero.

`DualGaugeObstruction4D` strengthens this exact limitation.
By the covering-space lift of the circle over the contractible
closed disk, a continuous diskwise normal rotation has a real
lift even on the boundary.
`swarm_disk_rotation_no_nonzero_turn` proves that such a rotation
cannot cancel any nonzero integer boundary turn.
`swarm_multiKink_no_diskGauge_additive_balance` therefore obtains
the same d = 0 conclusion even allowing an arbitrary continuous
disk-extendable rotation compensation.

The fact that an even winding may disappear under an ambient
full-frame homotopy is distinct from extending a normal rotation
over this disk with literal prescribed boundary framing. These
results do not exclude a different global modification of the
immersion, nor prove a general no-go statement for balanced duals.
An actual relative closed-sphere genericization and a geometric
construction which controls the signed count and full framing
together (or an independent argument that the new dual's signed
count is already zero) remain necessary. Neither balance nor
closed-dual assembly nor full protected patch agreement is
asserted just from the generic latitude result.

### 7.5 Wave 4 direct-overlay audit

All objects below are in `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/`.
Inherited 18:50 `ExtendedCapSep4D` is still hot and unchanged.
The other 22 substantive proof modules and the aggregate audit module
were built exclusively with the permitted direct build script.

| Core module | .olean bytes | Theorem audits |
|---|---:|---:|
| `OAI_SwarmTower_ExtendedCapSep4D` (resumed) | 1,047,416 | 9 |
| `OAI_SwarmTower_RerootedThreeLevel4D` | 2,992,040 | 12 |
| `OAI_SwarmTower_UpperAtlasSector4D` | 7,525,392 | 1 |
| `OAI_SwarmTower_BodySector4D` | 4,541,992 | 3 |
| `OAI_SwarmTower_BalancedDual4D` | 135,928 | 6 |
| `OAI_SwarmTower_OriginalRootThreeLevel4D` | 917,040 | 3 |
| `OAI_SwarmTower_Level3ControlledGraft4D` | 860,312 | 1 |
| `OAI_SwarmTower_ActualThreeLevelControlled4D` | 1,855,464 | 2 |
| `OAI_SwarmTower_Level4FromActual4D` | 1,616,952 | 2 |
| `OAI_SwarmTower_ExactRootCollar4D` | 695,808 | 1 |
| `OAI_SwarmTower_RerootedCarrier4D` | 570,080 | 4 |
| `OAI_SwarmTower_RootCompression4D` | 571,848 | 2 |
| `OAI_SwarmTower_RerootedStage4D` | 1,020,712 | 1 |
| `OAI_SwarmTower_RerootedHeight2_4D` | 313,040 | 1 |
| `OAI_SwarmTower_GenericStage3_4D` | 4,159,576 | 6 |
| `OAI_SwarmTower_FullGuardCollar4D` | 1,009,336 | 9 |
| `OAI_SwarmTower_RimGuard4D` | 352,552 | 2 |
| `OAI_SwarmTower_SeamRoomObstruction4D` | 305,224 | 4 |
| `OAI_SwarmTower_RerootedActualChart4D` | 2,496,216 | 1 |
| `OAI_SwarmTower_RerootedLevel4_4D` | 116,184 | 1 |
| `OAI_SwarmTower_SeamRelativeAssembly4D` | 587,232 | 2 |
| `OAI_SwarmTower_Level4OnlyPreparation4D` | 987,136 | 1 |
| `OAI_SwarmTower_DualGaugeObstruction4D` | 193,000 | 4 |
| `OAI_SwarmTower_Wave4Audit4D` (aggregate) | 5,056 | 80 repeated |

The aggregate imports all 23 substantive modules and the rebuilt
acceptance module together and independently prints all 78 Wave-4
core theorem audits (69 new since restart, 9 from the inherited
ExtendedCap module) plus the two acceptance consumers: **80 distinct
declarations**, every one exactly
`[propext, Classical.choice, Quot.sound]`, with no diagnostics.
The separate acceptance build printed **215 audits**, all exactly
the same standard axiom set and zero warnings/errors.
No new sorry, admit, custom axiom, or anonymous instance.
Reproduce without rebuilding any hot dependency:

```sh
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmTower_Wave4Audit4D.lean
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/Swarm_P1B_Tower.lean
```

**Frontier #5 remains OPEN** on the explicitly smaller Level-4
residual. Seam 1 and geometric Item 1 are closed; a fully balanced
generic closed dual and the final Level-4 packet producer are not.


---

## 8. AGY #17 FinalSeal suite: unconditional Gap-1 closure (embedded framed model outlet disks on resolved Stage-3 charts) and pure-manifold Frontier #5 reduction (2026-12-07 02:43 +08)

### Status summary (honest boundary)
- **Gap 1 (model-side embedded framed `.second` outlet disks `D_o` and separated open model rooms `U_mod` on resolved manifold Stage-3 charts): 100% UNCONDITIONALLY CLOSED.**
  Previously every downstream Frontier #5 seam (`SwarmL4SingleIndexPreCarrierOn`, `SwarmL4Finite2DObstacleSeam`, `SwarmL4HeightRaiseStructuredSeam`) had to postulate the 5 model-side fields `D_o`, `D_diffeo`, `D_germ`, `D_avoid`, `D_pair` because `swarm_exists_actual_rerooted_threeLevel` relied on opaque `OAIBridge.exists_multiKink_towerStage`. The 10-module `Poincare4DModern/Core/OAI_SwarmTower_FinalSeal_*.lean` suite (12,672 lines of Lean 4.35.0, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 anonymous `instance`, 0 legacy `OAI_SwarmTower_BodyStages4D` imports, 0 sibling `OAI_SwarmL4BodyPush_*` / `OAI_SwarmL4DualElim_*` / `OAI_SwarmL4Teardrop_*` imports) builds explicit, zero-isotopy multi-kink resolved stages equipped with pairwise-disjoint (on `closedUnitDisk`) embedded framed `.second` outlet disks `D_o` inside `ball 0 (1/2) ×ˢ ball 0 (1/2)` and transports them all the way through `squeezeNormal_A8`, Level-3 controlled grafting (`T₃.extend`), re-rooting, and global `sepLocallyFinite_disjointOpen` base separation on `M`.
- **Gap 2 (global cross-index Level-4 cap separation under frozen `V3BalancedCoreCaps_v2`): REMAINS OPEN.**
  Because AGY #40 (`l4SingleSeal_compactDualSphere_meridian_obstruction`, `l4SingleSeal_opaqueZ_obstruction_of_circleRetract`) and AGY #37 (`l4HR_fourLevel_prefix_inessential`, `l4HR_singleIndexSeam_forces_local_flatDisk`) formally proved that under frozen `V3BalancedCoreCaps_v2` a balanced Stage-2 cap `E.cap l` can link `Q.dual l`'s meridian (forcing dual-meridian ping-pong under `S_bal`-tubing alone) and that purely local height raising inside `U_k ⊆ N_sep k` cannot produce a `π₁`-null 3-level prefix, **`Poincare4DModern/Accept/Swarm_P1B_Tower.lean` is intentionally left UNTOUCHED and honest** (`Dec 6 20:37`, SHA-256 `f077c50be2afebef28f5d03ee1cfc58e3ce8c3e3e6c39c54c5d73213ec232cb0`). Frontier #5 (`P1BSeparatedGeometricTowerAssemblyV3_v2`) is now reduced strictly to the **pure-manifold** seams `SwarmL4PureManifoldFinite2DSeam` and `SwarmL4PureManifoldGlobalSeam` (only the 3 fields `cap`, `core_pair`, `small` — zero `D_o`, zero `U_mod`, zero `V_t`, zero `Ω`, zero `balanced = 0`, zero collar-germ isotopy, zero opaque `Z_prot`, zero spin hypothesis on `M`).

### Key architectural technique (zero-isotopy teardrop resolution)
1. **Exact site placement (`fsMultiKinkSite k i := ⟨multiKinkCenter k i, (3/4) * multiKinkRadius k, _⟩`)**: aligns `±I/3` directly with `multiKinkDP k i ±` and gives exact scaling `multiKinkCore σ (p_i.parametrize u) = fsAffineMap c_i (r/4) (kinkCoreRaw (σ i) (3 * u))` on `‖u‖ ≤ 4/3`, eliminating ambient isotopy completely (`e = Homeomorph.refl modelSphere`).
2. **Blended wedge thickening (`fs_exists_wedge_thickening_site`)**: determines orientation sign `ε_im := if 0 < detCyl 0 then 1 else -1` via IVT on `[-t/2, t/2]`, blends `α_cut x • s_cyl(x, y) + (1 - α_cut x) • s_out(x, y)` using `OAI.DifferentialTopology.exists_smooth_cutoff`, verifies `ThickeningAt` on both axes via block-triangular linear independence (`fs_block_localDiffeoAt`), and establishes automatic `NullhomotopicIn (isomorphismLocus ℂ ℂ)` for both `M = 1` and `M = conj` via `fs_nullhomotopic_pos_col1_det` (setting `sgn := ε_im * m_im`).
3. **Manifold transport & global separation (`fs_kinkyDisc_oai_stage_with_outletDisks` → `fs_level3_controlled_graft_chart_with_outlets` → `fs_exists_actual_rerooted_threeLevel_with_outletDisks` → `fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets`)**: since every closed model disk lands in `ball 0 (1/2) ×ˢ ball 0 (1/2) ⊆ ball 0 (7/8) ×ˢ ball 0 (1/2)`, `D_o ∘ squeezeNormal_A8 s ∘ D_o0 p` lands inside `U_int_model ∩ D_o '' (ball 0 1 ×ˢ ball 0 ε_box)` preserving `SameBoundaryGerm` definitionally under `towerStageMapOnConvexOpen_A8`.

### Exported flagship declarations & `#print axioms`
Every audited declaration across the 6 newly compiled modules depends strictly on `[propext, Classical.choice, Quot.sound]`:
- **`OAI_SwarmTower_FinalSeal_TeardropDisk4D`** (0 warnings, 12/12 audits): `contDiff_fsSmoothAbs`, `fsSmoothAbs_agreesOutside`, `fsSmoothAbs_gt_abs`, `fsThickRes_thickening`, `fsResCyl_embeddingOn`, `fsKinkTeardropInt_starShaped`, `fsNeck_starShaped_pos`, `fsRoundedTeardrop_ray_disjoint_all`, `fsStarCurve_radialDirection_diffeo`, `fsStarDisk_exists`, `fs_nullhomotopic_pos_col1_det`, `fsKinkSymChart_resCyl_u_deriv`.
- **`OAI_SwarmTower_FinalSeal_SingleTeardrop4D`** (0 warnings, 5/5 audits): `fs_continuousOn_clm_inverse`, `fs_prescribe_wedge_germs`, `fs_exists_towerStage_with_secondDisks`, `fs_localDiffeoAt_prod_real`, `fs_exists_collarBlended_starDisk`.
- **`OAI_SwarmTower_FinalSeal_TeardropLoop4D`** (2/2 audits; 1 non-blocking style linter warning at line 703:79 for `<;> norm_num`, kept hot): `fs_teardropSlit_u_deriv_re_pos`, `fs_exists_singleKink_teardrop`.
- **`OAI_SwarmTower_FinalSeal_MultiKinkOutlets4D`** (0 warnings, 3/3 audits): `fs_controlled_embeddedResolution`, `fs_exists_wedge_thickening_site`, `fs_exists_multiKink_towerStage_with_outletDisks`.
- **`OAI_SwarmTower_FinalSeal_RerootedOutlets4D`** (0 warnings, 4/4 audits): `fs_kinkyDisc_oai_stage_with_outletDisks`, `fs_level3_controlled_graft_chart_with_outlets`, `fs_exists_generic_actual_threeLevel_with_outletDisks`, `fs_exists_actual_rerooted_threeLevel_with_outletDisks` (returning `SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k`).
- **`OAI_SwarmTower_FinalSeal_BodyPushAndAssemble4D`** (0 warnings, 9/9 audits):
  - `fs_exists_actual_rerooted_threeLevel_with_outletDisks_in_open`
  - `fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets`
  - `fs_singleIndex_preCarrierOn_of_caps`
  - `fs_build_level4Only_of_preCaps`
  - `fs_pureManifoldFinite2D_of_finite2D`
  - `fs_p1b_tower_v2_of_pureManifoldFinite2DSeam : SwarmL4PureManifoldFinite2DSeam → P1BSeparatedGeometricTowerAssemblyV3_v2`
  - `fs_hP1B_v3_of_pureManifoldFinite2DSeam : P1BHeight2CoreCapSeparationV3_v2 → SwarmL4PureManifoldFinite2DSeam → hP1B_v3`
  - `fs_p1b_tower_v2_of_pureManifoldGlobalSeam : SwarmL4PureManifoldGlobalSeam → P1BSeparatedGeometricTowerAssemblyV3_v2`
  - `fs_unconditional_gap1_certificate`

### Rooted kernel gate results (`coord_lead/tools/gate_file.sh`, overlay `Poincare4DModern/Accept/.direct`, 9/9 PASS, 0 warnings)
| # | File | Root declaration | `visited` | Axioms | `sorryAx` | `unknown` | `unsafe/partial` | Exit / UTC |
|---:|---|---|---:|---|---|---|---|---|
| 1 | `MultiKinkOutlets4D.lean` | `Poincare4DModern.Core.fs_exists_multiKink_towerStage_with_outletDisks` | 54,502 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:40:50Z) |
| 2 | `RerootedOutlets4D.lean` | `Poincare4DModern.Core.fs_kinkyDisc_oai_stage_with_outletDisks` | 55,583 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:41:16Z) |
| 3 | `RerootedOutlets4D.lean` | `Poincare4DModern.Core.fs_exists_actual_rerooted_threeLevel_with_outletDisks` | 70,111 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:41:40Z) |
| 4 | `BodyPushAndAssemble4D.lean` | `Poincare4DModern.Core.fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets` | 70,131 | `[Classical.choice, propext, Quot.sound]` | `false` | `0 []` | `0 []` | `0` (18:41:55Z) |
| 5 | `BodyPushAndAssemble4D.lean` | `Poincare4DModern.Core.fs_build_level4Only_of_preCaps` | 53,130 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:42:06Z) |
| 6 | `BodyPushAndAssemble4D.lean` | `Poincare4DModern.Core.fs_p1b_tower_v2_of_pureManifoldFinite2DSeam` | 70,662 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:42:21Z) |
| 7 | `BodyPushAndAssemble4D.lean` | `Poincare4DModern.Core.fs_hP1B_v3_of_pureManifoldFinite2DSeam` | 84,405 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:42:44Z) |
| 8 | `BodyPushAndAssemble4D.lean` | `Poincare4DModern.Core.fs_p1b_tower_v2_of_pureManifoldGlobalSeam` | 70,584 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:43:00Z) |
| 9 | `BodyPushAndAssemble4D.lean` | `Poincare4DModern.Core.fs_unconditional_gap1_certificate` | 71,275 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` (18:43:15Z) |

### Full 10-module inventory & SHA-256 hashes (4 pre-existing hot modules kept untouched; 6 newly compiled)
Comment-stripped forbidden-token scan (`sorry`, `admit`, `axiom`, `instance`, `unsafe`, `implemented_by`, `native_decide`, `BodyStages4D`, `OAI_SwarmL4BodyPush`, `OAI_SwarmL4DualElim`, `OAI_SwarmL4Teardrop`): `TOTAL_FILES=10 TOTAL_HITS=0`.

| Module (`OAI_SwarmTower_FinalSeal_*`) | Lines | Status | `.lean` SHA-256 | `.olean` | `.olean` SHA-256 |
|---|---:|---|---|---:|---|
| `Stage3Model4D` | 575 | pre-built hot (untouched) | `5ed4dea70baf2e4c74aa8bfc3c54a3a32def956bfe43774fa3b119f819ca041b` | 1.8M | `3734964f51bd6d13e82e7573a96f62ae5fad3af691f66268f8dddd18dec319fb` |
| `TeardropSlit4D` | 938 | pre-built hot (untouched) | `963cc8da6e85ee850db9fe6e8492b0ae309282b5d814b53c738b9c42b00369f9` | 3.2M | `e9a8581d1efdb65566e9464183eb7050d6a0d06dec3487704162616df5299201` |
| `Stage3CornerTorus4D` | 716 | pre-built hot (untouched) | `7c1ccb2a54dc62ef02f5d34b7fcc3ccdf97d9e23e9c2c089a0d49897b8f27d0e` | 1.3M | `9671b6484b69a47bd954fda98261382b829f0c75f5c27c08d5054cd053e00527` |
| `TeardropChart4D` | 989 | pre-built hot (untouched) | `95f12f210c68f36a58e124e202b9430f37e2c03470feeed08c2c16677ef9ac2e` | 5.2M | `665a3090d97ad2c2dbf4197f5b02d79b12f9c8ac12c319472faa9d384e75aef0` |
| `TeardropDisk4D` | 2,205 | new (0 warnings) | `3a6756b5d82c726438f878bccbf078884c468d5c2abb0c528b30291011ce45d8` | 11M | `68bd914ce2d45b1194961cfd8cde069c5b5bb89a27776923a20f86d45f7f601f` |
| `SingleTeardrop4D` | 1,691 | new (0 warnings) | `18955f73a60ed1a1c8520220eee439e842b64963851c56848bc6bec2ae81a6ba` | 5.5M | `c44b89d53990ebd02393605ca57a7cc15f3ee4dc8664b764c9bb8d6eba5b5f60` |
| `TeardropLoop4D` | 1,055 | new (1 style lint at L703) | `90fa88d5eda015b3f507a0a43d557f25e106b77716d51a7bc441b8263a2b7491` | 6.7M | `2542c14a107ca1860d840f395287963f39255772312f8e01a7f1543c5c7c53e7` |
| `MultiKinkOutlets4D` | 2,244 | new (0 warnings, gated) | `b20b3a7d3619a0d28653c9bedc6e7beb58771e4a59cb25cf550f0b3f6660a9b0` | 4.6M | `59333352838539b1ccf281166b8357ae5c30a4066ddd331ca1611508bf53e612` |
| `RerootedOutlets4D` | 1,492 | new (0 warnings, gated) | `7e217866662255bc709daf2b5242b3a1f34b1a89e3d329e8fd1f3449bf98cb19` | 5.8M | `ef6b4e4559f7088a7648a7e361b0f87045c86b11f83fc695b9d30248e4ce420c` |
| `BodyPushAndAssemble4D` | 767 | new (0 warnings, gated) | `b50939ca7110a98b0e85bdad90409c159440146613ed056fb4a8f7b5df6979b4` | 3.5M | `8e56b8abb7fb44c5f99bb9bf750c1fded4c0b5e30a827236e8de4aa93bf0efa5` |
| **Total** | **12,672** | **10/10 hot** | | **49M (`du -ch`)** | |

### Exact remaining residual (Gap 2)
To close `P1BSeparatedGeometricTowerAssemblyV3_v2` unconditionally, it suffices to inhabit `Poincare4DModern.Core.SwarmL4PureManifoldFinite2DSeam` (or `SwarmL4PureManifoldGlobalSeam`): given our globally pairwise-disjoint `T : ∀ k, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k`, produce for each `k` (against finite nearby bases `L_near` with `|shell l - shell k| ≤ 2` and finitely many previously finalized smooth Level-4 pre-caps `C_prev`) a 3-field `SwarmL4PureManifoldCapData (T k).base ε_T` (`cap`, `core_pair`, `small`) staying in `sepShellBand ε_T (l4CrossShell ε_T OG k)` and disjoint from foreign bases in `L_near` and `C_prev`. Under frozen `V3BalancedCoreCaps_v2`, discharging this requires either upstream `Q.dual`-clear / zero-linking Stage-2 caps or full BKKPR Ch. 18 Prop. 18.1 height raising (Storey 1/2/3 contractions with internal dual gropes `F^±`).
