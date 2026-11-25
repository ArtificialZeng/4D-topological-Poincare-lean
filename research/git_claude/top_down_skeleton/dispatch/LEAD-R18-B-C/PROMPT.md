# LEAD-R18-B — H2: close leaf A3 on the canonical layout R2

Round 18, paired comparison (lead: Claude, 2026-11-25). Read FIRST and completely — it is binding:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md`.

- Your scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r18_h2_a3_c`
- Module prefix: `H2N`. Namespace `Poincare4D.H2N`, as in the lane.
- Time box: 180 minutes, hard. If you close everything earlier, stop and report at once: the time is measured.

## State (accepted by the lead's gates; not to be re-proved, copied or rebuilt)

The canonical H2 layout is revision R2 (`jointLayoutR2 O B X`, `jointSlabsR2`, `jointPushR2`, over `designedFitR2`). Leaf A3
of the H2 frame is REDUCED on it: by `Poincare4D.H2N.a3_on_jointR2_of_chambers` (module `H2NSlabRolesR2`) it follows from
collar data on the two pushed raw chambers, for every index `i : ℕ`, index 0 included:
`yChamber O i = markImage (rawMotionAt O i) (ySpec O i).rawMarking` and
`qChamber O i = markImage (rawMotionAt O i) (qSpec O i).rawMarking` (module `H2NChamberPieceR2`).

Read `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r17_h2_fit/t5/HANDOFF.md` (65 lines: the ten built modules, what each exports, what remains).
Already proved for both chambers, every `i`: `CorneredPiece` (`yChamber_piece`, `qChamber_piece`); the product germ with a
complete vertical flow and bevel locks (`yChamber_flowData`, `qChamber_flowData`); `chamber_side_nonempty`; the face atlases
(`chamber_faceCharts`, `uniformShellCharts`); the flow-to-collar engine `collaredFace_of_flow` (module `H2NFlowCollar`).

Your scope's environment is the one of `t5` with your `objects/` first. The lead's import probe `dev/probe/LeadImport.lean` did not finish before your launch: the machine is slow today, and the probe was stopped by the old 240 s cap while still loading, without any error message. The path is `t5`'s path with one empty directory in front, so no clash is expected. Run that probe as your first Lean action (the cap is now 900 s) and read while it runs.

DRAFTS. The previous session left three zero-`sorry` drafts that were never built:
`t5/dev/probe/H2NChamberBandsR2.lean` (710 lines; probed once, 27 errors, log in `t5/dev/probe/runs/061-H2NChamberBandsR2`),
`t5/dev/probe/H2NChamberCollarsR2.lean` (602 lines, never probed), `t5/dev/probe/H2NA3R2.lean` (41 lines, never probed).
They are unreviewed and may be wrong in substance, not only in syntax. You may use, repair, split or discard them; you are
responsible for what you submit. Modules are capped at 300 lines, so the two long ones cannot be submitted as they are.
A module of yours must not have the name of a module of the base environment.

## Targets — gate roots with EXACT names and types

Context: the variables of `H2NSlabRolesR2` — `{P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
[IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}`.

T1. `Poincare4D.H2N.yChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) : Nonempty (ComponentCollarData (yChamber O i))`

T2. `Poincare4D.H2N.qChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) : Nonempty (ComponentCollarData (qChamber O i))`

T3. `Poincare4D.H2N.a3_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)`, whose statement is EXACTLY the
conclusion of the accepted `a3_on_jointR2_of_chambers` — that theorem with its two hypotheses `hY`, `hQ` removed and nothing
else changed:
```lean
∃ A : JointMarkSupply (jointLayoutR2 O B X),
  A3Target (jointLayoutR2 O B X) (jointYInputFrom A) (jointQInputFrom A) ∧
  (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
    (A.Y i).seed ∈ interior ((jointLayoutR2 O B X).Yplus i).carrier \
      closure (jointYInputFrom A i).boundaryData.N) ∧
  (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
    (A.Q i).seed ∈ interior ((jointLayoutR2 O B X).Qplus i).carrier \
      closure (jointQInputFrom A i).boundaryData.N)
```
No hypothesis beyond `O`, `B`, `X` (and `O`, `i` for T1 and T2). `A3Target`, `JointMarkSupply`, `ComponentCollarData` are
frozen and never restated.

## Rules specific to this brief

- One canonical witness (COMMON §3.3): everything on `jointLayoutR2 O B X` and the two chambers above — no private layout,
  no other fit.
- Non-vacuity (COMMON §3.2): T1 and T2 hold for EVERY `i`, index 0 included, on both chambers; say in `HANDOFF.md` which
  accepted facts cover index 0 on `Q⁺` (the case that was empty on the old layout).
- A frozen statement that turns out false is reported with its compiled refutation and is NOT repaired silently
  (COMMON §3.5); the same for an intermediate statement of a draft.
- Audit, as a probe in `dev/probe/`: the constants of your modules (three standard axioms; nothing unsafe) and
  `#print axioms` of T1–T3.
- Only if T3 has an official exit-0 receipt and time remains: write `FOR_B1_B2.md` (at most 40 lines) — what the next H2
  rows B1 and B2 (revision R3c, `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16/leaves2/WAVE_R31.md`) need from the layout R2 and from A3,
  with exact constant names. No Lean for B1 or B2 in this run.

## Final message

As in COMMON §6. First line `CLOSED` only if T1, T2 and T3 are official exit-0 theorems with exactly the types above;
otherwise `REDUCED` with the exact remaining statements, or `REFUTED`.
