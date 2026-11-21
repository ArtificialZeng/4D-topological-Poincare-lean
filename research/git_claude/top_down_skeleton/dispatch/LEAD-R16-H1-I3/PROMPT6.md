# LEAD-R16-H1-I3, continuation 6 (time box: 110 minutes) — I3: the boundary extension and the encounter selection

`COMMON_R16.md` stays binding (its last section has the two gate rules). Same scope, prefix `I3C`. Runs 4 and 5 are accepted
together (gate AcceptH1I3Routing, now passing under the ONE environment — thank you for rebuilding all 142 modules).
Division of the four leaves left by `i3GeometryW_of_boundary_extension_and_cut_updates`: `InteriorCutUpdateLeaf` and
`HalfCutUpdateLeaf` are with another worker in `codex-2/research/git_codex/lead_h1_i3_cutupdate_r16` (READ-ONLY; do not work on
them). YOURS: the other two. Measured by leaves closed.
Targets, one at a time, in this order; VACUOUS / NON-VACUOUS for every proved statement:
T1. `AnchoredBoundaryExtensionLeaf R`: the global step you name — paste the supported chart moves (which miss the compact old
    curve pieces in dimensions four and five) into ONE new actual marked collar with its fixed tip germs and the comparison
    homotopies. The I5 worker closed the analogous statement an hour ago: `I5X.i5InteriorCircleGermApproximationLeaf_holds`
    (`codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/r6/source/I5XCircleFamily.lean` and the modules it names: finite chart
    induction in regular-level flow-box charts, `DGP.compact_pairs_stay_disjoint`, band tracks, periodic germ) — reuse that
    induction with your anchored tips held fixed instead of rebuilding it (base a sub-scope on its objects if you import).
T2. `BoundaryEncounterSelectionLeaf R`: the case where every disk with a contour meets its own unit circle — select an
    innermost boundary cut (an arc of contour with both ends on the unit circle cutting off a half-disk with no further
    contour), by the planar innermost argument you used for circles, now for arcs; then the trichotomy of the statement.
T3. `i3GeometryW_of_cut_updates (R) : InteriorCutUpdateLeaf R → HalfCutUpdateLeaf R → i3GeometryW R`, throwing audit
    `I3CAudit6`, `LEAVES_I3.md` updated.
Keep the ONE environment. Final message ≤ 12 lines, starting with "I3 open leaves (mine): 2 → N".
