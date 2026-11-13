# H4/H5 design specification — LEAD-CX-H45-DESIGN

Design author: interrupted Claude/Fable draft, completed and revised by Codex under
Claude leadership, 2026-11-14. Original theorem INCOMPLETE. All existence targets
below are OPEN definitions, not axioms or theorems. No external scope was edited.
F:n denotes a line in the supplied freedman1982.txt. No network used.

## 0. Review of the interrupted proposal

Kept: the SAME `PackageR3 B F`, three request families, a chosen source chart and
protected same-track return, one B formula per tower (K+ only for B0, K- for B(i+1)),
Casson then Whitney half-times, X action, offB/delta, and the conditional legacy
adapter. No lead decision is overturned.

Changes before freeze:
1. `Threaded` retains the bridge's exact `PlacementInput` and a relative
   standardisation of its projected placement. The draft allowed an arbitrary
   topological space/placement and discarded Theorem 5.1 provenance. `Produced`
   ties each returned chart to this very construction; H4 outputs retain it.
2. Restore the lead's EXACT `H3.BsupportR2` as `BSupport`. The draft replaced
   Casson support by the larger own chunk/two-slab region without a compiled
   refutation of the lead decision. That larger bound is only a diagnostic
   `BRegionSupport`, not the frozen action hypothesis. Possible support defects
   are reported to the owner, not silently repaired by weakening a statement.
3. Remove pre-freeze/compiled claims in inherited headers; add a throwing
   transitive constant-closure audit and source-bound official receipts.
4. State the limits of formula fields and of the empty-family sanity test.
   Neither is a proof of a nonempty Whitney trick or of a whole H3 package.

## 1. Printed steps and their Lean obligations

| Printed step | Source | Exact design object / status |
|---|---|---|
| Thread a topological 2-handle through each tower using 5.1 and 1.1 | p.450, F:3875-3878 | `Threaded`, `threadingTarget`, `suppliedThreadingTarget`; OPEN |
| All K+ and K- copies and all post-pass X towers | p.450, F:3876-3878 | `H4aTarget Pk`; H3 supplies J and minusRequest |
| Slide back along gradient lines to the containing tower's original level; X towers stay in their level | p.450, F:3878-3883 | `TowerTube`, `returnTarget`, `H4bTarget`; OPEN |
| Use the topological coordinates for the usual Whitney tricks at N1 and M2 | p.450, F:3884-3886 | `BSide.formula0/formula`, `XSide.formula`, action equations on the actual returned chart; construction OPEN |
| Ambient topological isotopy of descending 3-manifolds | pp.450-451, F:3886-3889 | `AmbientIsotopyR2`, `H5Output.b/x`; OPEN |
| Moved B three-handles miss the B two-handles | p.451, F:3889-3893 | `BSide.offB`; conclusion, not an input theorem |
| Exchange and cancelling handle body; move inverted B(i+1) handles too | p.451, F:3892-3899 | movedTrace/removed/added, `movedA` K- uses Bmove(i+1); H6 constructs exchange |
| Delta pattern of standard transverse points | p.451, F:3896-3900 | `XSide.delta`; conclusion, not merely integral pairing |

The displayed line ranges are local text provenance, not independent proofs of
all strengthened support/collar assertions. In particular full collar equality,
protected tubes, local finiteness and boundary fixing require geometric lemmas.

## 2. H4: exact supplier boundary and return

There is no proved universal `theorem51` in these consumer modules.
`PlacementContractR2.sourceTheorem51Target` is an OPEN Prop returning
`SourcePlacement G` on a `GeometricTower Q 5`. This is the source-level interface.
The request bridge's `PlacementInput rho` stores `SixStageGeometry`, that
`SourcePlacement`, `RawModelComparison` and `CollarLift` on the SAME source.
The last two are separate obligations, not consequences of printed 5.1 by fiat.
`placementOf` uses the existing `ControlledSBPlacement.toPlacement` projection;
no replacement topological-2-handle theorem is introduced.

The 1.1-style consumer is `OpenPairStandard` (setwise attaching pair). The actual
chosen-chart constructor requires the stronger, already existing
`RelativeOpenStandard` with FULL collar equality. Collar adjustment/normalisation
remains OPEN; it is not derived from a setwise homeomorphism here. `Threaded`
stores exactly this existing interface on the projected placement, and `chosen`
is `ThreadingContract.chosenHandleOfRelative`. `Produced c` retains its origin.

`TowerTube rho` uses `SameTrackTube R rho.flow S0 S1 rho.protectedSet` verbatim,
including flow-box, nonsingularity, height derivative, endpoint and avoidance.
It adds coverage of the entire source tower, tower inclusion at the destination,
and exact collar transport. This is a sufficient, possibly stronger subtarget
than returning only the compact chosen handle; its existence is NOT asserted.
`TowerTube.returned` is a bounded construction of `ReturnedHandle` for ANY chosen
handle that fits by this coverage. `requestTarget_of` combines the two outputs.

H4 requests are `Pk.J.Brequest`, `Pk.d.base.minusRequest`, `Pk.J.Xrequest`.
The package's `d` already identifies their flows with `F.flow`; H4 selects no
independent flow or request family. `H4Output` retains all three families,
provenance/coverage, both pushed collars and the X attachment shadow.
`H4Output.portH4` forgets K- and strengthens no claim. The legacy request-family
port lacks K-; the proposed owner edit retains it. Protected-set correctness and
simultaneous disjoint choices remain H3d/H4 geometry, not a formal choice lemma.

## 3. H5: one move, time concatenation, and what is missing

`BSide` uses the fields of `OneMoveActionR3` with a Whitney-half boundary condition.
`firstHalf t=t/2`, `secondHalf t=(t+1)/2`. On the first half Bmove is the package's
Casson isotopy; on the second it is Whitney after the time-one Casson map.
Coordinate equations are imposed on `whitney`, not on the whole Bmove.
For B0 there is one formula on the K+ returned chart; for B(i+1) one formula
on the K- returned chart. No second formula is attached to its K+ copy.
`plus_transport` retains the SAME exported flow on the moved K+ points.
`BSupport` is EXACTLY H3's K+ tubes, K- tubes, and Casson support bound.
`BRegionSupport` is a proved coarser diagnostic using `casson_support`.

`XSide` has one formula on each post-pass returned X chart, X tube support,
boundary/level conditions and local finiteness of the combined supports. Its
`delta` concerns the actual passed D and augmented A. Honest A columns stay fixed,
K+ columns move by Bmove i and K- columns by Bmove(i+1). These are definitionally
the sets used by H6 after the conditional adapter. `offB` concerns the RAW B
spheres under the concatenated motion; these are the endpoints H6 needs.

A formula field, start equality and action equality do NOT specify the usual
Whitney formula: any ambient isotopy induces such a continuous map (`motionOf`,
`formula_eq_motionOf`). They record the coordinate action, while offB/delta store
its required effects. Calling these fields a proved local Whitney trick would
be a conclusion in disguise. `RemovesPair` is an explicit endpoint specification
and has composition/no-repeat lemmas; it is NOT connected to tower attachments
by a new theorem in this packet. Missing leaves: construct the standard local
formula relative to the framed Whitney pair; extend to an ambient isotopy;
control other sheets, protected sets and supports; retain standard matched
points; compose finitely per level and locally finitely over levels. See DAG.

`H5BTarget` and `H5XTarget b` are bounded interfaces, not solved leaves: offB and
delta inside them remain outputs. `h5_assembly` requires an X action for the SAME
chosen B action. Separate Nonempty B and an unrelated X action do not suffice.
`H5Statement` is the stronger uniform design target for every H4 output, OPEN;
its sufficiency from current package fields is unproved. The downstream chain
only needs `H45Statement`: SOME compatible H4/H5 output for each package.
If simultaneous choices need additional geometry, strengthen the producer
premises by an owner revision; do not declare uniform solvability established.

## 4. Skeleton compatibility and H6 boundary

Unedited skeleton H4 is `Nonempty (ReturnedFamilyR3 J)` and omits K-.
Unedited H5 existentially supplies `PrescribedMotionR3`, the abstract owner
relation `D.whitney_formula`, and `WhitneyActionR3`. Its B support is only K+
tubes; boundary/level/action are imposed on the whole concatenated Bmove.
That is not the lead's half-time, one-K--chart specification.

`H5Output.toPort` therefore explicitly requires legacy support, whole-time
Bboundary, whole-time Blevel. `portH5` ALSO requires the arbitrary owner's
`D.whitney_formula` relation; no theorem can manufacture that relation for an
arbitrary RemainingGeometry record. `motion` in this adapter is a diagnostic
motion of the K+ charts under Bmove; it is not a second Whitney formula.
Four proved projection equalities identify H6's movedDescending/movedAscending
and removed/added with this output. No unconditional unedited-H6 reduction is
claimed. OWNER_EDITS_H45.md specifies the corrected action port; its carrier
projections remain unchanged. These edits are NOT applied outside scope.

## 5. Checks, limitations and acceptance

`legacy_point_on_track` proves: a raw intersection and the unedited Bsupport
force that point onto a flow track from a K+ copy level. Under the EXPLICIT
hypothesis that no such track exists, `legacy_support_rejected` gives IsEmpty.
This is a compiled conditional obstruction, not a counterexample instance of
all geometric input records. The dynamical claim that a stable/unstable
intersection cannot reach a different regular level is not formalised here.
Likewise `oneMove_point_on_track_or_casson_zero/succ` is only a necessary
condition under the lead's unchanged support bound. No lead decision is refuted.

Sanity: empty B/X tower-index families give an H4 output by Fin 0 elimination.
Identity B/X actions give H5 when Casson is identity and the original X pattern
is already standard delta. Those hypotheses are explicit; no whole blueprint,
H3 package or nontrivial geometric existence is constructed. This is an honest
conditional empty-family instance, not a claimed unconditional model of H1-H3.
Two successive RemovesPair certificates on the SAME pair are rejected because
the first removes that pair. This does not prove that two coincident formulas
are intrinsically contradictory; it rejects two sequential tricks on that pair.

Official receipts, freeze hashes and the closure audit are recorded in REPORT.
Compilation certifies definitions and conditional reductions, not any of the
OPEN H4/H5 producers or the original Poincare theorem. Independent review pending.
