# Codex #1 — Frontier #6 (Step 1B) checkpoint

**Status: PARTIAL — FRONTIER #6 IS NOT CLOSED.** The two cancellation
modules are now green and additional stage-5 assembly lemmas have compiled.
The unconditional acceptance exports have not been proved and have not been
created. In particular, do not treat the compiled assembly helper as a
proof of `W2PreparedLeveledTrade5D` or mark Layer 3 sealed.

## Verified compiled results

All listed source files have fresh `.olean` files. Lake's module-specific
trace logs contain zero warnings and zero errors for these files. The source
scan found no `sorry`, `admit`, custom `axiom`, or `instance` declarations.
Frozen dependencies may replay their pre-existing warnings; those files
were not changed.

| Module suffix (under `Poincare4DModern.Outer.BKKPR20_Step1_`) | LOC | Object | Errors | Warnings |
|---|---:|---|---:|---:|
| `SwarmTrade04A_CancelCore` | 2,633 | fresh | 0 | 0 |
| `SwarmTrade04B_LowerAndCancel` | 2,217 | fresh | 0 | 0 |
| `SwarmTrade05A_InteriorAssembly` | 193 | fresh | 0 | 0 |
| `SwarmTrade05B_CollarFinalize` | 186 | fresh | 0 | 0 |
| `SwarmTrade05C_StripBirths` | 144 | fresh | 0 | 0 |
| `SwarmTrade05D_BirthBounds` | 173 | fresh | 0 | 0 |
| `SwarmTrade05_Assemble` | 138 | fresh | 0 | 0 |

Total in the seven audited modules: **5,684 LOC**.

## Work completed

- **04A CancelCore:** fixed the remaining no-goals elaboration error in the
  crossing-flow computation and removed owned-module warnings. All five
  printed axioms checks pass, including the single-pair cancellation.
- **04B LowerAndCancel:** repaired the complete-flow and height-hit arguments,
  exact signed chart ray calculations, open-neighborhood gluing, simultaneous
  height shifts, disjoint height/radius block schedule, local cancellation,
  and final bounded-spread proof. The final public theorem now compiles.
  Important input detail: `hother_crit` is strengthened to
  `(1.5 : ℝ) ≤ F x` for criticals other than the paired families. The original
  weaker disjunction was insufficient for Step A's critical-free descent
  to height 0.43. The stronger condition is consistent with the intended
  exact-leveled no-0/5 input after all directed index-one points have been
  assigned partners, and must be explicitly discharged in the final
  application. The Step A avoidance proof uses actual forward-ray uniqueness
  and the nonconvergence part of `hKavoid_p`, not a fabricated height exclusion.
- **05A InteriorAssembly:** extends a pure-2/3 exactly leveled interior
  Morse pair to a capped-cylinder function and bounded-spread output.
  Proves compact-radial critical finiteness and index uniqueness from actual
  surviving Morse charts. Preserves the witness, smooth radius, and
  restricted collars.
- **05B CollarFinalize:** restores actual unit vertical fields near both
  ends after the trades, using shrunk collars, smooth gluing through
  untouched height neighborhoods, and the compiled height-band spread
  estimate. Thus the interior construction need not use a verticalized
  strict-wall field.
- **05C StripBirths:** constructs pairwise-disjoint locally finite open
  birth domains from distinct points in the regular middle strip,
  arbitrary prescribed valid birth heights, radial anchors, and protected
  middle-level neighborhoods; applies the compiled adapted-birth family
  theorem. Also proves that full periodic circle images admit pairwise
  disjoint locally finite radial-controlled open neighborhoods.
- **05D BirthBounds:** proves the exact critical-set accounting for the
  simultaneous births, preservation of both old critical germs, support
  membership for the born criticals, a general strict compact-edit height
  confinement lemma, and its application to every actual birth support.
- **05 Assemble:** obtains the simultaneous adapted source, both mutually
  disjoint belt-circle families, and the genuine centered regular strip
  over height 5/2. It imports 04B and all the new stage-5 helpers; the
  last single-target build completed successfully (3814 jobs).
  It does **not** yet combine the actual two directed trades.

## Exact axiom audit

Collected from each module's current Lake `.trace`; all entries are
exactly the standard three axioms.

```text
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04A_CancelCore.lean:2627:0: 'Poincare4DModern.Outer.w2_swarm_exists_invariant_tube_bump_idx1_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04A_CancelCore.lean:2628:0: 'Poincare4DModern.Outer.w2_swarm_disjoint_open_nhds_of_compact_lf' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04A_CancelCore.lean:2629:0: 'Poincare4DModern.Outer.w2_swarm_compact_tube_height_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04A_CancelCore.lean:2630:0: 'Poincare4DModern.Outer.w2_swarm_transversality_idx12_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04A_CancelCore.lean:2631:0: 'Poincare4DModern.Outer.w2_swarm_single_pair_cancel_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04B_LowerAndCancel.lean:2215:0: 'Poincare4DModern.Outer.w2_swarm_directed_lower_and_cancel_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05A_InteriorAssembly.lean:192:0: 'Poincare4DModern.Outer.w2_swarm_assemble_interior_trade_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05B_CollarFinalize.lean:185:0: 'Poincare4DModern.Outer.w2_swarm_finalize_trade_with_vertical_collars_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05C_StripBirths.lean:142:0: 'Poincare4DModern.Outer.w2_swarm_place_strip_births_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05C_StripBirths.lean:143:0: 'Poincare4DModern.Outer.w2_swarm_disjoint_circle_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05D_BirthBounds.lean:170:0: 'Poincare4DModern.Outer.w2_swarm_birth_family_critical_germs_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05D_BirthBounds.lean:171:0: 'Poincare4DModern.Outer.w2_swarm_compact_edit_strict_interval_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05D_BirthBounds.lean:172:0: 'Poincare4DModern.Outer.w2_swarm_birth_family_support_height_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05_Assemble.lean:136:0: 'Poincare4DModern.Outer.w2_swarm_middle_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05_Assemble.lean:137:0: 'Poincare4DModern.Outer.w2_swarm_adapted_belt_and_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Separate, uncompiled setup draft found on disk

`BKKPR20_Step1_SwarmTrade05A_SetupAndBirth.lean` was not part of the
seven audited modules. It appeared as a separate draft during this run
(mtime 15:54), not authored or edited by this agent. I attempted its
single-target build after finding it: it **fails** with elaboration
errors and contains two explicit proof placeholders near the end of
`w2_swarm_directed_morse2_escape_5d` (lines 710–711). It is **not
imported** by the green `SwarmTrade05_Assemble` module and has no
verified `.olean`. Its advertised cylinder-exit and birth-spread
theorems have not yet been written in that draft. Do not include it
in a clean audit or infer that the advertised geometric engines exist.

## Remaining nontrivial proofs (not merely elaboration)

1. Instantiate the joint belt-circle index family, its radial finiteness
   and protected neighborhoods, and a height/radial schedule for the
   simultaneous forward and reverse births. Establish the complete
   controlled-spread conclusion for the born pair using the newly
   compiled 05D critical-set, old-germ and strict support-height facts.
2. Export exact attaching/belt transits from the local births to the
   unmodified regular strip and prove the parameterization with the
   required rotation. In particular, the exported
   `W2SwarmBirthData5D` exposes forward attaching traces and inner adapted
   charts, but its interface does not expose the original flowbox height
   and field equations or the blended chart field throughout the outer
   birth annulus. Those facts occur in the proof of the private
   `exists_local_adapted_23_birth_5d` in frozen 02A. A new allowed
   `05*.lean` proof must establish the needed transit facts rather than
   silently assuming them.
3. Use the controlled homotopies and scheduled collar twists of 03 to
   connect each original belt circle to the corresponding born attaching
   circle with the exact parameter-preserving transits and escaping
   complementary angles required by 04B. Certify all obstacle sets and
   the uniform radial spread of the born/twisted field.
4. Apply `w2_swarm_directed_lower_and_cancel_5d` on the genuinely
   prepared forward family; use height/field reversal and actual
   preserved reverse transits to apply it on the reverse family.
   Supply the compact slab hypotheses, finite anchors, chart bounds,
   no-other-critical condition and avoidance hypotheses. Establish that
   every surviving born partner has the correct exact critical height
   (3 for forward survivor, 2 for reverse survivor) via controlled
   invariant tube height shifts; preserve all old 2/3 critical germs.
5. Pass the resulting interior pair and surviving chart certificates to
   `w2_swarm_finalize_trade_with_vertical_collars_5d`; prove the original
   `W2PreparedLeveledTrade5D` without new assumptions.
6. Only after that proof, create `Accept/Swarm_S1B.lean`, export
   `swarm_step1b_leveledTrade` and
   `swarm_step1b_closed := step1B_closed swarm_step1b_leveledTrade`
   using frozen `Accept/S1B.lean`, then build and audit both exports.

No use of the refuted `W2LocalTradeMove_FAB3` was made. No frozen source
or active-peer-owned file was edited. No global Lake build or clean was
run. No acceptance declaration, custom axiom, or proof placeholder was
introduced for an unproved goal.

## Reproduce the current single-target build

```sh
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05_Assemble
```

The module-specific evidence is in:
`.lake/build/lib/lean/Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade*.trace`.

## Wave 2 resumed checkpoint — 2026-12-06 17:10 MYT

Frontier #6 remains **not closed**. The resumed 05E file now compiles,
and the following additional 05F helper modules compile with only the
three standard axioms in every printed check. No frozen source was edited.

* `05E_BirthTransits`: recovered the rebuilt simultaneous birth family
  retaining the original flowbox height and positive vertical directions
  for both the old and blended birth field. The two declarations
  `w2_swarm_birth23_morseGrad2_euc_transits` and
  `w2_swarm_simultaneous_adapted_23_birth_transits_5d` are green.
* `05F_BirthPlacement`: strengthened strip placement; proved the strip
  projection is constant on original positive-collinear curves whose
  endpoints lie in the regular strip; proved global spread of the whole
  birth field from no-crossing of distinct protected strip supports;
  combined the forward and reverse belt families with finite radial
  anchors and pairwise-disjoint open neighborhoods.
* `05F_DualBirths`: instantiated disjoint strict original/edited height
  windows (2.41,2.43) and (2.57,2.59), old-germ preservation, exact
  critical-set accounting, and controlled spread, using 05D.
* `05F_OuterTransits`: certified straight height passages through the
  actual blended outer annulus for both original and born fields,
  extending both angularly parametrized attaching circles to the outside
  of every compact birth support.
* `05F_ProjectedCircles`: projected the outer attaching circles to
  genuine regularly immersed, injective-on-one-period, smooth periodic
  circles of the original common middle level. Proved the parameterwise
  equality of their strip projection at the inner and outer endpoints
  and the exact `Ψ` identities.
* `05F_BeltBirths`: instantiated the actual simultaneous births on a
  leveled adapted source using both original belt families, marked
  parameter-zero points, and small protected middle-level chart balls
  suitable for the homotopy theorem of 03. The compact edits have strict
  height confinement, preserve all old critical germs, and the actual
  born field has global positive-collinear radial spread **≤ 42**.

All completed modules have fresh `.olean` objects. The old 13 compiled
SwarmTrade objects have not been modified in source. No global lake build
or clean, no acceptance file, and no proof placeholders have been added.


## Wave 2 post-restart checkpoint — 2026-12-06 18:00 MYT

**Frontier #6 is still OPEN.** No acceptance file or unconditional export
has been created. The previously hot ten 05E/05F objects were retained.

The resumed PreparedTwists and IntegralTransits files now compile. In
PreparedTwists, factoring the dependent output into
`W2SwarmBeltBirthTwistOutput5D` resolved the elaborator's escaped free
variable; the output also retains the actual disjoint protected
middle-level sets and their birth-support projection certificates.
The scheduled twists are instantiated on the actual simultaneous birth
family, not assumed. IntegralTransits fixes the endpoint closure and
reparametrization bookkeeping, proving genuine open-time-domain integral
transits.

Additional compiled modules (all module-specific errors/warnings zero,
all printed axiom checks use exactly the three standard axioms):

* `05F_PreparedTwists`: `w2_swarm_belt_birth_twist_5d`.
* `05G_IntegralTransits`: `w2_swarm_full_flow_matches_segment_5d`,
  `w2_swarm_integral_transit_of_height_path_5d`.
* `05G_TransitComposition`: genuine finite integral transits; extension
  to open endpoints, transfer under pointwise equality on the segment,
  and exact composition through one compact cutoff flow.
* `05G_RegularTransits`: the regular-strip and scheduled-twist
  integral transit theorems, including exact reversal.
* `05G_PreparedBounds`: both directed compact radial slab hypotheses
  for middle-band edits, old non-extremal other-critical height bounds,
  injectivity/disjointness of the two born partner maps, and the
  04B chart height bounds after shrinking each old chart radius to
  (11/5)*d while retaining the required arc radius.
* `05G_BirthStripAvoidance`: original strip projection of a flowbox
  point equals the projection of its central vertical translate;
  an outer sphere fiber cannot meet the compact birth support at
  or beyond the outer height, and the other supports are excluded
  by the actual disjoint protected projection neighborhoods.
* `05G_LocalBirthTransits`: both inner birth passages as actual
  finite open-domain integral transits with the exact rotated
  coordinates (-r*sin θ, r*cos θ), and no critical points on the
  closed segment (the lower passage ends strictly below the born
  index-two height).

The latest single-target build of LocalBirthTransits completed with
3827 jobs. No frozen file was changed, and no global Lake build or
clean was run.

Still to be proved: compose the outer birth passages with the actual
protected strip approach and scheduled twists and with the original
belt arcs/escaping angles; instantiate both 04B calls using all their
inputs; construct disjoint controlled invariant tubes for moving the
surviving index-two and index-three partners to 2 and 3, respectively.
The last step must rule out obstructing connections before using a
height shift that retains the field (the target order of the surviving
born partners is opposite their birth-window order). No assumption of
those escapes or of same-leveling for an arbitrary edited field is
justified by the present results.

## Wave 2 final audit of this resumed turn — 2026-12-06 18:15 MYT

**Frontier #6 is not closed. Layer 3 cannot yet be marked sealed.**
No `Accept/Swarm_S1B.lean` was created. The final gate was consequently
not run; doing so before the unconditional theorem exists would not
constitute evidence of closure.

Further completed modules after the 18:00 checkpoint:

* `05G_BirthOuterIntegral`: the rotated outer blended annuli themselves
  give genuine regular integral transits. The untouched strip
  approach/departure segment is rigorously transferred to the actual
  simultaneous born field using the protected projection sets and
  closed-support germ argument.
* `05G_BirthLegs`: concatenates the complete untouched strip segment,
  outer blended annulus, and inner attaching sphere in each direction.
  The exact rotated endpoint parameter is unchanged, and all
  points of the full closed segment are certified noncritical.
* `05G_BeltArcTransits`: a zero coordinate vector in a smooth chart
  fixes a point of a complete flow, via uniqueness. The original
  directed belt crossing arc is now an exact regular integral transit
  all the way from its original Morse-chart point to the middle circle.
* `05_Assemble`: retains the actual adapted Morse-model chart at
  every old critical, proves both forward and reverse chart-zero
  certificates, and exports `w2_swarm_adapted_belt_birth_twist_5d`.
  This theorem genuinely assembles the simultaneous births and twists
  on the complete index-one and index-four families of the original
  leveled source. It is a **preparation theorem only**, not a trade
  theorem or an acceptance proof.

Latest single-target build:

```text
Build completed successfully (3835 jobs).
```

Reproduce with:

```sh
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05_Assemble
```

The complete 05E/F/G + assembly closure has **21 fresh objects**, zero
owned-module warnings/errors, zero source placeholders or custom axiom
or instance declarations, and **45/45** clean printed-axiom checks.
All initial ten 05E/F objects retained their original timestamps.
The uncompiled 05A_SetupAndBirth draft remains unused and unaudited.

### Exact outstanding proof obligations

1. Truncate the original directed arc at the actual lower twist boundary
   using a regular height hit and the original strip projection. Transfer
   it to the born/twisted field below that boundary. Compose with the
   scheduled-twist integral transit and the newly completed birth leg
   (reverse the upper leg and coordinate-reorder its born index-three
   chart). The original source chart bounds, complete birth legs,
   exact twist transits, and original full crossing arc now exist;
   their final simultaneous `hconn_arc` instantiation is not yet written.
2. Convert the original `hoff_esc` angle data to actual transits hitting
   directed height 0.40. If the original escape stops above 0.40, apply
   critical-free compact backward descent; if below, truncate by IVT.
   Use periodicity for all angles in (0,2π). Compose and transfer
   these transits, preserving the stated regularity and height bounds.
3. Supply the actual final `hother_crit` using the complete paired
   original families, born critical accounting and strict window bounds;
   use the compact slab lemma, radial anchor finiteness, partner chart
   bounds and the explicit field agreements. Instantiate both 04B calls
   and reverse the second result, preserving the opposite family's
   transits and old middle germs. No 04B call on these actual prepared
   families has yet been verified.
4. Prove the surviving-born-partner level moves. This is a genuine
   geometric proof obligation, not a mere tactic repair: invariant-tube
   bump existence in 02B requires every relevant incoming sphere
   trajectory to reach the lower end of its tube's height interval.
   After reversal, the analogous condition is outgoing escape for the
   upward-moving survivor. Germ preservation alone does not establish
   these global escapes. In particular, a field-preserving shift that
   reverses the heights of two surviving criticals must exclude
   connecting trajectories between them, and exact same-height moves
   must exclude connections to old criticals at the target height.
   Prove this using the actual geometry or make an additional
   certified controlled field edit; do not add the escape condition
   as an extra assumption to the frozen frontier.
5. Only then feed the pure-2/3 leveled output and survivor charts to
   05B_CollarFinalize and create/audit the unconditional acceptance
   exports. No unproved assertion, placeholder, or bypass was added.

### Final object and source scan

| Module suffix | LOC | Object status |
|---|---:|---|
| `05E_BirthTransits` | 1954 | fresh |
| `05F_BeltBirths` | 131 | fresh |
| `05F_BirthHomotopies` | 177 | fresh |
| `05F_BirthPlacement` | 329 | fresh |
| `05F_DualBirths` | 85 | fresh |
| `05F_DualTwists` | 180 | fresh |
| `05F_OuterTransits` | 218 | fresh |
| `05F_PreparedTwists` | 238 | fresh |
| `05F_ProjectedCircles` | 217 | fresh |
| `05F_ScheduledBirthTwists` | 78 | fresh |
| `05F_TwistConnect` | 152 | fresh |
| `05G_BeltArcTransits` | 124 | fresh |
| `05G_BirthLegs` | 118 | fresh |
| `05G_BirthOuterIntegral` | 163 | fresh |
| `05G_BirthStripAvoidance` | 144 | fresh |
| `05G_IntegralTransits` | 177 | fresh |
| `05G_LocalBirthTransits` | 107 | fresh |
| `05G_PreparedBounds` | 164 | fresh |
| `05G_RegularTransits` | 119 | fresh |
| `05G_TransitComposition` | 145 | fresh |
| `05_Assemble` | 236 | fresh |

### Printed axioms in the final build

```text
'Poincare4DModern.Outer.w2_swarm_birth23_morseGrad2_euc_transits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_simultaneous_adapted_23_birth_transits_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_place_transit_strip_births_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_strip_collinear_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_birth_spread_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_joint_belt_neighborhoods_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_dual_transit_births_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_outer_vertical_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_circular_outer_transits_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_projected_outer_circle_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_belt_family_transit_births_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transfer_regular_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_agreement_off_height_windows_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_rephase_circle_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_scheduled_twist_in_preserved_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_homotopy_family_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_dual_scheduled_twists_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_full_flow_matches_segment_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_integral_transit_of_height_path_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_of_segment_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_transfer_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_trans_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_strip_integral_transit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_twist_integral_transit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_reverse_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_both_compact_cancellation_slabs_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_old_other_directed_critical_height_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_born_partner_window_injective_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_shrunk_belt_chart_height_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_box_project_to_central_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_outer_fiber_height_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_outer_fiber_avoids_supports_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_inner_lower_transit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_inner_upper_transit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_outer_integral_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_untouched_strip_transit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_lower_leg_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_upper_leg_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_chart_zero_fixed_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_original_belt_arc_integral_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_belt_birth_twist_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_adapted_chart_zero_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_middle_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_adapted_belt_and_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_adapted_belt_birth_twist_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Wave 3 resumed final-seal checkpoint — 2026-12-06

**Steps 1–3 are kernel-checked on the actual simultaneous prepared birth/twist families.**
The new theorem `w2_swarm_actual_cancel_5d` invokes both 04B cancellations (the second after
reflection, preserving its whole directed chart/trajectory data before the call). It returns
`Nonempty (W2SwarmUnleveledSurvivors5D T)` rather than asserting the frozen frontier prematurely.
Its classification contains precisely the allowable surviving critical types: old index 2 at
height 2 or reverse-born index 2 in (2.57,2.59); old index 3 at height 3 or forward-born
index 3 in (2.41,2.43). The output retains exact adapted Morse germs, uniform spread,
and end agreement. Both old middle germs are preserved. The reverse born chart is re-ordered
with the verified `w2_swarm_reverse_morseGrad2_3_to_2_5d` coordinate equation.

The 04B public interface gives exact half-band agreement and surviving critical germs, not
a certificate of disjointness of its compact supports from whole survivor invariant tubes.
The new proof does **not** infer global escape from those germs. The actual birth placement
also does not certify avoidance of all old middle stable/unstable spheres. Global separation
and exact invariant-tube leveling remain to be verified before the frozen statement can be
claimed. The parallel SwarmEscape modules are outside this write ownership.

Additional verified helpers in 05I provide compact radial-height slabs, critical-anchor
finiteness, and the interior-range condition using a compact backward-flow trap contradiction
(not an unsupported range-preservation assumption). `w2_swarm_finalize_leveled_survivors_5d`
implements the exact 05B finalization from an already exactly leveled survivor certificate.
It is explicitly not a theorem that such a certificate exists.

### Verification

Single-target command: `lake build Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05I_SurvivorLeveling`
(using the requested Lean 4.35 PATH). Final result: `Build completed successfully (3847 jobs).`
13 compiled 05H/05I objects, 34/34 standard-only axiom checks, no owned-module warnings/errors
in the final build, no source placeholders, custom axioms, or anonymous instances in these modules.
Existing dependency warnings are replayed by Lake; no frozen dependencies were edited.
All 20 E/F/G objects plus the existing 05_Assemble object remain hot.

| Module suffix | LOC | Object status |
|---|---:|---|
| `05H_ActualCancellations` | 385 | compiled |
| `05H_BeltCancelInputs` | 138 | compiled |
| `05H_BothCancellations` | 137 | compiled |
| `05H_ConnectingArcs` | 136 | compiled |
| `05H_DirectedInputs` | 105 | compiled |
| `05H_DualCancel` | 134 | compiled |
| `05H_EscapeTransits` | 176 | compiled |
| `05H_OppositeCancel` | 91 | compiled |
| `05H_PreparedTransits` | 105 | compiled |
| `05H_SurvivorGerms` | 59 | compiled |
| `05H_TwistedLegs` | 192 | compiled |
| `05I_InteriorBounds` | 145 | compiled |
| `05I_SurvivorLeveling` | 125 | compiled |

Exact final printed axiom output (wrapped lines joined):

```text
'Poincare4DModern.Outer.w2_swarm_transit_split_height_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_strip_projection_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_to_lower_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_from_upper_strip_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_vf_neg_neg_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_backward_regular_band_transit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_original_belt_escape_integral_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_original_belt_escape_at_040_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_outer_circle_in_W_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_birth_window_on_W_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_twisted_birth_legs_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_reflect_lie_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_reflect_crit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_original_cross_start_bound_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_original_directed_escape_inputs_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_connect_prepared_lower_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_connect_prepared_upper_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_terminal_time_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_transit_refine_upper_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_cancel_prepared_directed_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_neg_spread_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_reflect_morse_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_cancel_input_of_agreement_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_belt_cancel_inputs_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_cancel_both_directed_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_adapted_germ_shift_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_adapted_germ_congr_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_actual_cancel_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_no_low_excursion_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_survivor_interior_bounds_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_survivor_radial_slabs_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_survivor_finite_crit_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_germ_to_collar_chart_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_swarm_finalize_leveled_survivors_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Acceptance gate:** `Accept/Swarm_S1B.lean` has not been created. The requested
`gate_file.sh` check is deliberately not run against a nonexistent acceptance theorem.
No unconditional `W2PreparedLeveledTrade5D` is asserted at this checkpoint.

### Verified finalization bridge (follow-up)

`05I_LeveledBridge.lean` adds `w2_swarm_finalize_refined_survivors_5d`: given a
certified exact-height survivor edit that agrees with the cancelled pair outside
(1.65,3.35), it composes the end agreement back to the adapted original source,
re-establishes the interior bound, and invokes the exact vertical-collar finalizer.
It assumes the edit as data, not its existence.

Single-target result:

```text
'Poincare4DModern.Outer.w2_swarm_finalize_refined_survivors_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3848 jobs).
```

Updated total: 14 compiled 05H/05I objects, 35/35 standard-only printed axiom
checks, zero owned-module warnings/errors in the final target closure.

Final audited checkpoint (20:11 local): the exclusive-owned closure has
14/14 compiled objects and 35/35 standard-only printed axioms. The independent
SwarmEscape codimension-2 and core objects exist, but the full survivor leveling
theorem is not yet available as a checked object. No files in that parallel
agent's ownership were edited or rebuilt. The remaining geometric task includes
same-window survivor-to-survivor escape, cross-window separation, and exclusion
of connections to old target-height criticals; merely preserving critical germs
cannot discharge these conditions. The proof of the frozen statement and the
acceptance export remain withheld.


---

## AGY #12 Final Seal — Frontier #6 Closed Unconditionally (Layer 3 Sealed)

**Status:** **CLOSED UNCONDITIONALLY** (`0 sorry`, `0 admit`, `0 custom axiom`, `0 unsafe/partial`, `0 anonymous instance`, `0 owned-module warnings`).

### Architecture Summary (`05J_*` → `Accept/Swarm_S1B.lean`)

Instead of iterated multi-pass radial-shell self-clearing on arbitrary distinct heights in `(2.41, 2.43)` / `(2.57, 2.59)` (which would compound radial spread across passes), the `05J` chain equalizes the born pair heights **before** cancellation inside the pairwise-disjoint strip-projection sectors of `W2SwarmBeltBirthTwistOutput5D`, producing an exact **four-level** post-cancellation structure where same-window survivor-to-survivor saddle connections are structurally impossible:

1. **`BKKPR20_Step1_SwarmTrade05J_LevelShiftEngine.lean`** (1,223 LOC):
   - `w2_swarm_05j_regular_hit_transit_5d`, `w2_swarm_05j_sep_escape_past_level_5d`: codimension-2 escape separation (`w2_swarm_escape_global_codim2_sep_5d` + `w2_swarm_escape_sep_flow_transit_5d` / `w2_swarm_escape_moat_shell_spread_5d`) driving compact trajectories past regular intermediate levels while preserving global uniform radial spread.
   - `w2_swarm_05j_equi_down_shift_5d`, `w2_swarm_05j_equi_up_shift_5d`: simultaneous equi-level invariant-tube height shifting (`02B_HeightShift5D`) for locally finite equal-height critical families whose escape tubes are pairwise disjoint by forward/backward flow uniqueness.
2. **`BKKPR20_Step1_SwarmTrade05J_PreCancelEqualize.lean`** (1,501 LOC):
   - Equalizes all born `q₃ (.inl i)` UP to exact height `2.46` and all born `q₂ (.inr j)` DOWN to exact height `2.54` inside pairwise-disjoint birth sectors (`w2_swarm_strip_collinear_projection`) while keeping `X = R.X_tw` identically fixed and staying disjoint from shrunk cancellation charts.
   - Invokes `w2_swarm_belt_cancel_inputs_5d` + `w2_swarm_cancel_both_directed_5d` to export `W2SwarmFourLevelSurvivors5D` and `w2_swarm_05j_four_level_cancel_5d`, leaving survivors strictly at exact four levels: `2` (`I₂_old`, idx 2), `2.46` (`I₃_surv`, idx 3), `2.54` (`I₂_surv`, idx 2), `3` (`I₃_old`, idx 3).
3. **`BKKPR20_Step1_SwarmTrade05J_FourLevelToLeveled.lean`** (636 LOC):
   - Three single applications of `w2_swarm_escape_global_codim2_sep_5d` (Stage A cross-window `S¹` vs `S¹` at `2.50`, `1 + 1 < 4`; Stage B `I₃_surv` vs `I₃_old` `S¹` vs `S²` in `(2.59, 2.95)`, `1 + 2 < 4`; Stage D1 reflected `I₂_surv` vs `I₂_old` `S¹` vs `S²` in `(2.05, 2.41)`, `1 + 2 < 4`) paired with two `w2_swarm_05j_equi_up_shift_5d` shifts move all `I₃_surv` to exact height `3` and all `I₂_surv` to exact height `2`, fixing `{g ≤ 1.65 ∨ 3.35 ≤ g}` identically and preserving global radial spread.
   - Exports `w2_swarm_05j_radial_slabs_of_ends_5d`, `w2_swarm_05j_exists_level_pt_5d`, `w2_swarm_05j_level_four_level_5d`.
4. **`BKKPR20_Step1_SwarmTrade05J_FinalAssemble.lean`** (63 LOC):
   - Wires `w2_swarm_05j_four_level_cancel_5d` + `w2_swarm_05j_level_four_level_5d` + `w2_swarm_finalize_leveled_survivors_5d` to unconditionally prove `w2_swarm_05j_prepared_leveled_trade_5d : Poincare4DModern.Outer.W2PreparedLeveledTrade5D`.
5. **`Poincare4DModern/Accept/Swarm_S1B.lean`** (26 LOC):
   - Exports:
     - `Poincare4DModern.Accept.swarm_step1b_leveledTrade : Poincare4DModern.Outer.W2PreparedLeveledTrade5D`
     - `Poincare4DModern.Accept.swarm_step1b_closed : Poincare4DModern.Outer.BKKPR20Step1BObligation5D_v2`

### Verified Artifact Hashes & Hygiene

| File | LOC | SHA-256 |
| :--- | ---: | :--- |
| `Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05J_LevelShiftEngine.lean` | 1,223 | `1c709ffe2fd543908b8954c3e299ea3ca34d499900cd21d11b58f47ecc1d1199` |
| `Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05J_PreCancelEqualize.lean` | 1,501 | `960702dfac3282ae67a33aaa7d79efb1595900c291323c7943d554ef6f36cc08` |
| `Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05J_FourLevelToLeveled.lean` | 636 | `696721ef9e10d554c682f7a596b1317630dea5dd75fc8186250dbd7e951a9868` |
| `Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05J_FinalAssemble.lean` | 63 | `dc3b1f0009f00ccf09d53eaedb960cfb7e8348443757b541cecf39567a883a4a` |
| `Poincare4DModern/Accept/Swarm_S1B.lean` | 26 | `f471374301e09400fb03ad531b2b3bfe67713a35470863fe395befc5fff69907` |

- Total new code: **3,449 LOC** across 5 owned files. Zero edits to `05A..05I`, `SwarmEscape_*`, or any frozen files.
- Source scan (`grep -En '\b(sorry|admit|axiom|instance|unsafe|partial)\b'` across all 5 files): `CLEAN_SOURCE_SCAN` (0 hits).

### Verified Single-Target Build & Rooted Kernel Gates

Single-target build:
```text
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.Swarm_S1B
'Poincare4DModern.Accept.swarm_step1b_leveledTrade' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.swarm_step1b_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3861 jobs).
```

Rooted gate #1 (`Poincare4DModern.Accept.swarm_step1b_leveledTrade`, `exit=0`):
```text
GATE_SCRATCH=/tmp/gate_swarm_s1b bash coord_lead/tools/gate_file.sh Poincare4DModern/Accept/Swarm_S1B.lean Poincare4DModern.Accept.swarm_step1b_leveledTrade .lake/build/lib/lean
sha256=f471374301e09400fb03ad531b2b3bfe67713a35470863fe395befc5fff69907
WALK root=Poincare4DModern.Accept.swarm_step1b_leveledTrade visited=59834
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Accept.swarm_step1b_leveledTrade : Poincare4DModern.Outer.W2PreparedLeveledTrade5D
```

Rooted gate #2 (`Poincare4DModern.Accept.swarm_step1b_closed`, `exit=0`):
```text
GATE_SCRATCH=/tmp/gate_swarm_s1b_closed bash coord_lead/tools/gate_file.sh Poincare4DModern/Accept/Swarm_S1B.lean Poincare4DModern.Accept.swarm_step1b_closed .lake/build/lib/lean
sha256=f471374301e09400fb03ad531b2b3bfe67713a35470863fe395befc5fff69907
WALK root=Poincare4DModern.Accept.swarm_step1b_closed visited=72777
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Accept.swarm_step1b_closed : Poincare4DModern.Outer.BKKPR20Step1BObligation5D_v2
```
