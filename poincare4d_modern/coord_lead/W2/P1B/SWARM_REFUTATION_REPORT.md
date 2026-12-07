# Codex #3 — Decision 4 / Level-4 helper report (2026-12-06)

**Status: PARTIAL, compiled and independently closure-walked. Neither old
frontier proposition is yet unconditionally refuted at its exact type. The
full Decisions 8–9 V2 handoff witness and global Level-4 construction remain
open.** Do not change the frontier or credit either residual as closed on
the basis of these results.

## 1. Files and build

Only the following assigned source files were added/edited in this run:

- `Poincare4DModern/Core/OAI_SwarmP1B_RefuteAndNonVac4D.lean`
- `Poincare4DModern/Accept/Swarm_P1B_Refutation.lean`
- `Poincare4DModern/Final/Attack_Swarm_P1A_Torus.lean`
- `Poincare4DModern/Core/OAI_SwarmP1B_Level4Gauge4D.lean`
- this report.

The pre-existing Torus_Core and Torus_Sheets source files were left unchanged.
There were no writes to any other prover's source files, frozen source,
vendor source, or Lake configuration. The checkpoint's listed SHA-256
hashes for all existing literal file paths checked (including the frozen
interfaces, acceptance files, frontier, and lakefile) match.

From the project root, these individual builds passed:

```sh
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmP1B_RefuteAndNonVac4D.lean
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Accept/Swarm_P1B_Refutation.lean
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmP1B_Level4Gauge4D.lean
../toolchains/lean-4.35.0-darwin_aarch64/bin/lake build Poincare4DModern.Final.Attack_Swarm_P1A_Torus
```

The direct script has no execute permission on this checkout; invoking it
with zsh works without modifying permissions. Direct-built objects reside in
`Poincare4DModern/Accept/.direct/Poincare4DModern/`; the Torus object resides
in `.lake/build/lib/lean/Poincare4DModern/Final/`. The new source modules
emit no warnings in the successful builds. The Lake build does replay old
module-system warnings from existing dependencies; those are not new source
warnings and were not modified. There was no global build or clean.

## 2. Old frontier #4: local no-retraction attack and exact conditional bridge

### Completed

- `Core.swarm_brouwer_standardHandle` proves a fixed point for **every**
  continuous self-map of the actual product of two closed 2-disks. It retracts
  the Euclidean 4-ball onto the rescaled product by clamping each coordinate,
  and calls `DiffTop.brouwer_fixed_point_stdDisk 4`, which is proved from
  `no_retraction_stdDisk`.
- `Core.swarm_crossing_disks_intersect` proves the crossing obstruction for
  **all** continuous replacement core maps, with exact coordinate boundary
  circles and complementary open slab confinement. At a fixed point of the
  clamped correction map, neither coordinate can be on the unit boundary;
  clamping is inactive, so the two replacement maps have equal values.
  This is stronger than checking intersection of the original linear disks.
- `Core.swarm_smooth_local_enlargement_nonvacuous` builds actual
  `SmoothCap4D` records `A,A',B` in `Euc4` with two framed boundaries. In
  product coordinates the original frames are
  `(u,w) ↦ (u,w/4)`, `(v,w) ↦ (w/4,v)`, with crossing core planes. A
  replacement for the first is
  `(u,w) ↦ (u, β(u)e + w/4)`, where
  `β(u) = smoothTransition(2 - 4 ‖u‖²)` and `e=(2,0)`.
  Each frame comes from a globally smooth diffeomorphism, with invertible
  derivatives; the complete framed attaching region is retained, and the
  **full replacement frames**, not merely their cores, are disjoint. The
  original frames are contained in their respective complementary slabs.
- `Core.swarm_smooth_local_fixed_slabs_refuted` turns those concrete smooth
  records into an unconditional negative statement for the local fixed-frame-
  carrier cap problem while exhibiting disjoint larger-carrier replacements.
- `Core.SwarmCrossingSlabCertificate` states a sufficient additional geometry
  on the actual V3 data: an injective coordinate map from the ambient manifold
  to the two coordinate planes, slab bounds on both entire old working
  neighborhoods, and the prescribed exact cap-core seams.
- `Core.swarm_old_caps_impossible_of_slabs` proves
  `¬ Nonempty (V3BalancedCoreCaps Q)` from this certificate at distinct
  labels. `Core.swarm_old_sep_refuted_of_slabs` lifts it to a conditional
  refutation of the **exact** old proposition
  `P1BHeight2CoreCapSeparationV3` with its actual input fields. Both generic
  cap preparations (including triple-free refinements) and the controlled
  transverse-copy factory are discharged by existing producer theorems.
  They are not postulated in the certificate. The old frozen declaration
  has no inner-collar inclusion argument, unlike the repaired declaration.

The Accept file exposes `swarm_p1b_old_sep_refuted_of_slabs`,
`swarm_p1b_local_enlargement_nonvacuous`,
`swarm_p1b_smooth_local_enlargement_nonvacuous`,
`swarm_p1b_smooth_local_fixed_slabs_refuted`, and
`swarm_p1b_v2_of_embedded_caps`.

### Not completed

The requested `Accept.swarm_p1b_old_sep_refuted : ¬ P1BHeight2CoreCapSeparationV3`
is NOT asserted. One still needs a concrete inhabited `P`, `OG`, two
actual A3 height-two models, N₀, and `Q`, and proof of all clearances/control
and crossing certificate. The local A3 meridian/collar lemmas do not
supply a full `TwoScaleProp16_1Output` or its two-label crossing geometry.
In particular a single transverse intersection of the existing top caps
alone does **not** imply that all possible replacement caps in their full
neighborhoods must intersect. The formal slab restrictions (or a suitable
relative linking variant) have to be verified on those neighborhoods.

## 3. Decisions 8–9: V2

The disjoint enlarged smooth cap pair above is a concrete non-vacuity result
for the **local model**. It is not an inhabitant of the full V2 handoff.

`Core.swarm_embedded_cap_balance` proves the actual
`discSelfInterSignSum orient D = 0` for an injective cap core, by proving
the ordered double-point set is empty. `Core.swarm_v2_of_embedded_caps`
constructs `Nonempty (V3BalancedCoreCaps_v2 Q N_sep)` from a separated
embedded full-frame cap family and the prescribed enlarged neighborhood
and clearance hypotheses. It discharges the finite-double-point,
nonzero-sign, no-triple, balance, and core-plus-boundary pairwise-disjoint
fields, so a concrete construction need not separately prove them.

The requested `Accept.swarm_p1b_v2_nonvacuous` for the complete
`κ = Fin 2` crossing height-two handoff is NOT asserted. The missing work
is the two-grope witness above and actual separated replacement top caps
with all body, dual, collar, neighborhood and control constraints.
Consequently Decisions 8–9 have not been passed for that type.

## 4. Old frontier #3: inflated bands

`Final/Attack_Swarm_P1A_Torus.lean` imports the pre-existing Sheets/Core
files. The following additions are checked:

- `swarmInflationDiffeo` is the global smooth diffeomorphism
  `(u,w) ↦ (u, bandInflate(‖u‖) • w)` and its smooth inverse.
  `swarmInflationDiffeo_regular` proves invertible derivatives everywhere.
- `swarmInflatedWhitney0` and `swarmInflatedWhitney1` are injective
  normal frames; the former agrees with the standard framing outside the
  narrow inflation band.
- `swarm_inflated_whitney_circle_collision` proves that for every pair of
  parameter-circle points of norm 2/5, the corresponding inflated normal
  fibers intersect in the interiors of BOTH normal disks. Explicit normal
  coordinates are `(w+shift)/101` and `(u-shift)/101` with
  `shift=(40,0)`. This is the needed universal collision, not a single
  selected pair which may be removed by punctures.
- `not_p1aStage4TorusAttachments_piece_of_inflated_whitney_pair` feeds the
  collision into `not_p1aStage4TorusAttachments_piece_of_colliding_circle_fibers`,
  which uses the frozen `stage4_piece_requires_extended_band_pairwise_v3`
  and the retained-circle argument.

The precise unconditional export
`Final.not_p1aStage4TorusAttachments_piece` is **not** asserted. The
missing constructor is an actual `P1APreparedStage3Output_piece` with
`CrossGeneric`, `BadCentral`, and the two inflated band framings at
distinct labels and bandStart ≤ 1/4. The existing Sheets and Core modules
give substantial local ingredients but not that record. Do not confuse
the conditional theorem for that record with its existence.

## 5. Standalone Level-4 helper

`Core/OAI_SwarmP1B_Level4Gauge4D.lean` imports the V2 interface and
read-only vendored OAI LocalFraming/IsolateCollars only (not any active
tower lane).

- `swarm_local_resolved_cap`: in an arbitrary injective local coordinate
  map, the resolved cylinder and its local meridional disk are individually
  injective on the bounded strip and unit disk; their images intersect
  precisely in the attaching circle. Uses the vendored smooth local
  resolution with positive parameter and explicit chart radius estimate.
- `swarm_level4_secondGauge`: localizes an arbitrary prescribed circle
  map and extends it smoothly over one selected `.second` handle
  generator. It is literally 1 near the base and every other generator,
  including the matching `.first` one.
- `swarm_level4_secondGauge_cancels_loop`: cancels the entire circle
  transition loop up to homotopy, without restricting winding to even
  integers.
- `swarm_level4_secondGauge_cancels_frame`: for an arbitrary continuous
  **oriented** invertible real normal-plane transition loop A, supplies
  a smooth supported gauge so that A composed with its rotation is
  homotopic to the identity *in the normal-plane isomorphism locus*.
  This is stronger than a nullhomotopy after inclusion into the
  ambient 4-frame group. No spin assumption occurs.
- `swarmNormalGauge` and its zero/norm/carrier/agreesNear lemmas show the
  product-coordinate change is an actual homeomorphism, fixes the entire
  zero section, preserves fiber radii and thickened carriers, and is
  exactly the old germ on unchanged regions for **any ambient target**.

The global resolution of `Q.dual` to an embedded 0-framed capped genus-g
surface, simultaneously gluing all signed self-crossing charts with
exterior/dual clearances, is NOT proved. Nor is the numerical normal Euler
identity of the actual chosen fourth-stage surface. The proved
normal-plane transition-loop cancellation is the needed gauge component,
once a producer identifies the particular relative clutching loop with A
and realizes the relevant germ geometry. Changing a trivialization alone
does not change the intrinsic Euler class of a fixed closed normal bundle;
the claim must be about the relative boundary framing used by the
attachment. No such Euler-zero assertion was introduced as an axiom.

## 6. Verification

All exported theorems in the four added source files have `#print axioms`
checks, each reporting exactly `[propext, Classical.choice, Quot.sound]`.
The added source files contain no proof placeholders, custom axioms,
anonymous instances, unsafe/native-decide/implemented-by workarounds, or
linter suppressions. Successful final source builds are warning-free.

The existing read-only `coord_lead/tools/gate_file.sh` additionally
recompiled scratch copies and walked these five theorem closures.
Each gate exited 0 and reported exactly the allowed axioms,
`sorryAx_reached=false unknown=0 unsafe_or_partial=0`.

| Root | Constants visited |
|---|---:|
| Accept.swarm_p1b_old_sep_refuted_of_slabs | 61,187 |
| Accept.swarm_p1b_smooth_local_fixed_slabs_refuted | 42,950 |
| Accept.swarm_p1b_v2_of_embedded_caps | 46,661 |
| Core.swarm_level4_secondGauge_cancels_frame | 49,939 |
| Final.not_p1aStage4TorusAttachments_piece_of_inflated_whitney_pair | 52,699 |

All of these are partial results; the lead must still decide adoption of
any repaired interface. No claim of an unconditional Poincaré proof,
frontier closure, or full witness is made.
