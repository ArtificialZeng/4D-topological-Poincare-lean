# LEAD-R16-H7-SEAM, continuation 7 (time box: 100 minutes) — MASTER FRAME, revision R3: COMPARE, orientation, then the model

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new modules with suffix `R3`. Run 6 is accepted (gate
AcceptMasterFrameR2). `jointActiveModel_empty` is exactly the kind of answer the soundness test was for.
LEAD DECISIONS.
(1) COMPARE. The survival clause of `OrientedCellNormalizationR2` (`codex/research/git_codex/lead_h2_frame_r16/r2/source/
    H2FCompareR2.lean` l. 56–70) asks that the characteristic class be non-zero in `(W, previous)`, where the 3-cells that
    kill it are present; the mathematics (Freedman F:3854–3873, Siebenmann's excision argument) only gives survival in the
    FILTERED pair before the killing cell. Adopted: `survives` is asserted in the local pair `(previous ∪ range e, previous)`
    — the excision input — and `previous` is not a free field per cell but the NAMED filtration stage of the same export, so
    all cells read one filtration. But first walk the consumers: `h3b_of_jointR4` gets nonsingularity from `Q.identified` and
    `excisionR4 Q.cellular`, not from COMPARE. List every declaration of the master proof that reads `CompareTargetR2` or
    `compare{2,3}_ne_zero…`. If the root `H9Target` proof reads nothing of it, DROP COMPARE from the contract (smallest
    contract wins) and keep the repaired statement only as an H2-side note; if something reads it, keep exactly that much.
    COMPARE is owned by YOUR frame from now on (it is an H345 leaf); the H2 frame is being revised separately (`…/r3`,
    in progress, read-only) and will not redefine it.
(2) Orientation. An independent hunt with compiled probes
    (`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_master_hunt_r16_agy`: `REPAIRS.md` item 4,
    `source/MHAH7SOrient.lean` `not_h67Leaves_of_even_preChunk_side_upper_off_bottom`; gate passed) shows `flipEven = true`
    with `ExchangedSeamIncidence` and `ItineraryRemainder` forces every even `(S.Z i).upper` into the bottom face, against the
    H2 frame (`H2FData.lean` l. 55–66: even `lower = bottom`, `upper = top`) and `ExchangedChunkR4.side_chart_eq`. Reproduce
    it. Adopted: the H2 convention STAYS; H7S changes (`flipEven := false`, seam incidence restated for even/odd seams),
    checked against F:3568–3570 and F:3637–3639 and against your own three-chunk model. If you find the hunt wrong, rebut it
    with a compiled inhabitant.
(3) The same hunt's items 1 and 3 (`MHAFinalBelt`, `MHALiveSupport`) should already be met by R2: compile the check that the
    R2 contracts escape both probes. Item 5: `Diagram106Labels` stays a parameter for now, with the hypothesis
    `LabelsAdmissible labels` that the H2 frame R3 is freezing (cite by name; do not import an unfinished module — take it as
    an abstract predicate argument if needed).
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. The consumer walk and `H345LeavesR3.lean` / `H7SStatementsR3.lean` (frozen, official compile, freeze file,
    `CHANGES_MASTER_R3.md`).
T2. `poincare_of_all_named_leaves_R3 : H9Target`.
T3. THE test again: `H345SanityR3.lean` — the four contracts inhabited TOGETHER on one model with an active B tower and at
    least three populated chunks (`jointActiveModel_nonempty`), or the next conflicting pair of leaves, proved.
T4. `MASTER_R3.md` (≤ 80 lines) with open counts and the named witnesses; audit `H345AuditR3`.
Final message ≤ 15 lines.
