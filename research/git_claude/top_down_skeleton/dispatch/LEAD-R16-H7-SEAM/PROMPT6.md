# LEAD-R16-H7-SEAM, continuation 6 (time box: 100 minutes) — MASTER FRAME, revision R2: the H5 read is still the refuted legacy one

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new modules with prefix `H345` (suffix `R2`).
The master frame is accepted (gate AcceptMasterFrame), but an independent review with compiled probes shows that one of its
contracts is UNSATISFIABLE in every non-trivial case:
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_r3_agy/REVIEW_H5_BELTS.md` and its probe
(`probe_h5/dev/probe/ReviewH5Port.lean`: `h345_liveWholeMotion_legacy_support_impossible`, `r2_port_legacy_support_impossible`,
`h345_h5Read_active_b_impossible`). `H345.H5ReadR4` and `LiveWholeMotionLeaf` (`H345Motion.lean` l. 45, 48, 70–75) and
`PortH6.ActionR4` (`H456H6.lean` l. 269, 272) still carry the frozen H5 output, which
`frozen_h5_active_b_impossible` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row11_frame_r16`) proves empty
whenever a B tower has an active Whitney pair, and the legacy `K⁺`-only whole-motion support, refuted on off-track B towers.
So `poincare_of_all_named_leaves` is, as it stands, a theorem with an unsatisfiable hypothesis. First verify the probes (compile
them in your scope); if you can rebut them, do so by a compiled inhabitant.
Decision of the lead: the repaired belt interface `R11F.R2` (`BeltData`, `FinalPairing`, `h5TargetAt_of_leaves`) replaces the
legacy H5 read everywhere; support is `BsupportR2`; the legacy `RemainingGeometryR3.whitney_formula` is dropped in favour of
`WhitneyFormulaLeaf`; the whole-motion boundary and level laws are DERIVED from the Casson and Whitney laws, not assumed; the H4
request carries the corrected stage (`R10F`, see `codex-4/research/git_codex/lead_row10_frame_r16`, continuation 3 in progress)
and the retained geometry is the canonical R4.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. `H345LeavesR2.lean` (frozen, official compile, freeze file) and the R2 port of the H6 action read; `CHANGES_MASTER_R2.md`.
T2. `poincare_of_all_named_leaves_R2` with the same conclusion `H9Target`.
T3. THE test of soundness: `H345SanityR2.lean` — a compiled model on which ALL FOUR contracts are inhabited TOGETHER (one
    anchored realization, one layout, one exchange family) AND which has an ACTIVE Whitney pair and at least three chunks, so
    that no contract is satisfied only by an empty or trivial family. If the four cannot be inhabited together even on a
    model, find which pair of leaves conflicts and prove it.
T4. `MASTER_R2.md` (≤ 80 lines): the tree with open counts after the change; which contracts need a named canonical witness
    before their leaves are dispatched in parallel. Audit `H345AuditR2` (no well-founded-recursive helpers).
