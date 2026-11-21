# LEAD-R16-H2-FRAME, continuation 3 (time box: 90 minutes) — H2 frame revision R3: the hunt's repairs, one layout by name

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new sub-scope `r3/` based on `r2/`, prefix `H2F`
(suffix `R3`). Your frame R2 was hunted by an independent reviewer with compiled probes:
`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_master_hunt_r16_agy` (`REPAIRS.md` items 2 and 5, `SUSPECTS.md`,
`source/MHAB3Traces.lean`, `source/MHAExistentialTrap.lean`; gate AcceptMasterHunt passed). First reproduce those two probe
modules in your scope; if you can rebut one, do it by a compiled inhabitant. LEAD DECISIONS:
(1) B3: `B3aTargetR2` + `B3bTargetR2` force `Disjoint (twoTrace j) (threeTrace k)` across any intermediate critical value
    (`b3a_b3b_forces_disjoint_traces`). Adopted repair: in `B3bTargetR3` the literal range EQUALITIES become inclusion plus
    centre/core preservation (`range (M.cut p).cell ⊆ twoTrace j`, `final (twoCenter j) = p.val`, likewise for 3-cells) — but
    FIRST list every consumer that reads the equality (H3 handle centres, `blueprintR2`, chunk Morse and slab readouts, the H345
    export leaves) and keep whatever they really need as separate exact fields.
(2) Orientation: the H2 convention STAYS (even `lower = bottom`, `upper = top`); the H6–H7 frame is being changed to match
    it. State the face/side orientation equations of `(L.Z i)` explicitly in `FrameChecksR3`, so that frame can read them.
(3) `H6ConsecutiveWindows F.windows` becomes a field of `FrameChecksR3` (it is proved: `e1a_consecutive` in
    `codex-3/research/git_codex/lead_h2_e1_a1_r16`); `E2IncidenceR3` covers `i = 0`; Spec 5 inheritance is restricted to
    non-away slabs, as in `REPAIRS.md` 5(b).
(4) Labels: there is NO canonical `Diagram106Labels` constant yet (the printed Diagram 10.6 is not in the repository — do not
    invent one). Instead freeze `LabelsAdmissible labels` = exactly the conditions violated by the hunt's degenerate instance
    (`degenerate_labels_inherited_empty`), make it a hypothesis of the frame, and write `LABELS_NEEDED.md` (≤ 20 lines): the
    precise facts about the figure the frame uses, so that the human can read them off the printed page.
(5) Layout: the frame takes the layout, slabs and push as EXPLICIT arguments (no `∃`), to be instantiated by the named
    `H2J.jointLayout` (in progress in `codex-3/research/git_codex/lead_h2_e1_a1_r16/joint`; the earlier `canonicalLayout`
    carries A2 but its A3 inputs are empty at a pushed corner — see that scope's `CANONICAL.md`). Do not import that scope.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. Reproduce the probes; `CONSUMERS_B3.md`; `H2FStatementsR3.lean` (frozen, official compile, freeze file, `CHANGES_R3.md`).
T2. `h2Target_of_leaves_R3` (same conclusion) and the re-compiled readouts.
T3. Non-vacuity: a compiled model with a critical value strictly between a 2-cell and a 3-cell on which `B3aTargetR3` and
    `B3bTargetR3` hold TOGETHER; `E2IncidenceR3` exercised at `i = 0`; `not_old_...` facts for what R3 replaces.
T4. `WAVE_R3.md`: the H2 leaf list on R3 (name, exact type, PROVED / OPEN, which run or scope owns it, whether its proof must
    be re-based) — E1, A1, A2 are proved; B2 is on its R3b; A3 waits for `jointLayout`.
Final message ≤ 15 lines.
