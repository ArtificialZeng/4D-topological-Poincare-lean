# LEAD-R16-CX-H1-I5, continuation 7 (time box: 110 minutes) — I5 is closed; now two leaves of I3

`COMMON_R16.md` stays binding (read its last section again: two gate rules were added at 02:00Z — one environment per
scope, no unsafe or well-founded recursion in owned modules). Run 6 is accepted (gate AcceptH1I5Closed on `r6/`):
`i5GeometryW_holds` is the first H1 geometry leaf proved with no hypothesis this round.
NEW SCOPE (write only here): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i3_cutupdate_r16`, prefix `I3U`,
made with the lead's scope tool on top of your `r6` environment plus the I3 scope's built objects.
H1 now needs I3 and I4. I3 (`codex-2/research/git_codex/lead_h1_i3_chain_r16`, READ-ONLY, its owner is working there on the
first three of its five leaves and on an environment repair) is reduced by
`I3C.i3GeometryW_of_boundary_selection_and_cut_updates` to five leaves (`LEAVES_I3.md`). The LAST TWO are yours:
`InteriorCutUpdateLeaf R` and `HalfCutUpdateLeaf R` (`source/I3CExchangeSelection.lean` l. 91–115): given an exchange state and
an interior cut circle with a matching interior disk request (respectively a boundary cut), there is an interior
(respectively half) exchange at that exact site whose every result with `InvUpTo 2` carries a new exchange state of strictly
smaller complexity. You know this machinery from the I5 side (innermost contours, trade cost, regularity transfer for
untouched points under `Res.neat`).
Note: the I3 scope's CURRENT environment file is being repaired; if one of its modules does not import under your path, use
the scope's earlier environment record for the base and say so — do not edit that scope.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 20 minutes). Truth check of both statements on degenerate inputs (a cut circle that is the whole boundary, a disk
    with one contour, complexity 1, the result of a subtraction that disconnects the disk); what inhabits `ExchangeState`
    and `InteriorDiskRequest` on the ACTUAL anchored realization (the I3 owner's run 4 says the actual marked disks supply
    admitted collars and an isolated interior contour supplies the exact request). Counter-instance and minimal repair if
    one is false.
T2. `InteriorCutUpdateLeaf R`: the exchange at the cut disk; the new state after the result (surviving disks, transported
    marks and regularity, the contour count drops).
T3. `HalfCutUpdateLeaf R`: the half exchange along the flat arc, then the remaining circle cut in the same mode.
T4. Both as theorems `interiorCutUpdateLeaf_holds`, `halfCutUpdateLeaf_holds` with a throwing audit; non-vacuity on the
    cylinder witness. Residues as NAMED statements with exact types.
Final message ≤ 14 lines, starting with "cut-update leaves: 2 → N open".
