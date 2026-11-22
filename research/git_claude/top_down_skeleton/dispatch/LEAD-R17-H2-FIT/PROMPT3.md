# LEAD-R17-H2-FIT — continuation 3: finish A3 on the R2 layout

Your run was accepted (gate AcceptR17H2A3Walls: the nine `t4` modules; wall and rim charts for all four roles and every index,
the cornered pieces of Y⁺ and Q⁺, the ball-slab collared faces, the vertical field). The common rules still bind:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- THE LEAD DECIDES: layout revision R2 is ADOPTED — `jointLayoutR2`, `jointSlabsR2`, `jointPushR2` over `designedFitR2` are the
  canonical H2 layout from now on (`a2_on_jointR2` gated; your review found every needed certificate present).
- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r17_h2_fit/t5`
  (nested, created by the lead; its environment sees the parent's and `t4`'s objects; import probe
  `dev/probe/LeadImport.lean`, run 001, passed). `t4` and the parent are accepted and READ-ONLY; your unbuilt drafts in
  `t4/dev/probe/` may be copied into `t5/source/` under new module names.
- Module prefix `H2N`, new module names only. HARD TIME BOX: 120 minutes; final message by minute 115.

## Targets, in order (your own list of what remains)

**T1 — the short slabs.** `A3ProtectedBands` on each ball slab `ballSlab O i B`, and the assembly of the four short-slab
roles (`ySlabMarksOf` / `qSlabMarksOf`) — your drafts `H2NSlabSupplyR2`, `H2NSlabRolesR2` are NOT BUILT and count for nothing
until they are.

**T2 — the two pushed raw chambers.** `ComponentCollarData` (`CorneredPiece`, the three `CollaredFace`s, `A3ProductGerm`,
`A3ProtectedBands`) on `markImage (rawMotionAt O i) (ySpec O i).rawMarking` and on the `qSpec` one, for EVERY `i : ℕ` including
zero (drafts `H2NChamberPieceR2`, `H2NChamberBevelR2`). The index-zero Q⁺ bevel is the case that failed on the old layout:
give its non-vacuity fact explicitly.

**T3 — A3 (gate roots).** The actual supply
`Poincare4D.H2N.jointMarkSupplyR2 (O) (B X) : JointMarkSupply (jointLayoutR2 O B X)` as a closed definition, and
`Poincare4D.H2N.a3_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) : …` — the full conclusion of
`a3_from_jointMarkSupply` instantiated at `jointMarkSupplyR2` (the frozen `A3Target` on the R2 layout with the two families of
rounded inputs, and the two seed-and-admissibility clauses). No hypothesis beyond `O`, `B`, `X`.

**T4 — after T3, one page `FOR_B1_B2.md`:** which inputs of H2's rows B1 and B2 (statements R3b; the proposed revision R3c
"admissible inputs have no unmarked physical end") are now supplied by `jointMarkSupplyR2` — name each consumer input and the
term that supplies it — and which are still missing. No proof; names and types only.

## Boundary conditions

- ONE canonical witness: everything is on `jointLayoutR2 O B X`. Nothing on the old layout, on a ball model alone, or on a
  private variant counts toward T3; a model lemma is a tool, the closed term on the layout is the result.
- Frozen, never edited: `A3Target`, `JointMarkSupply`, `A2TargetR2`, `ComponentCollarData`, `A3ProtectedBands`, `CorneredPiece`,
  `CollaredFace`, the H2 frame statements, and every accepted module.
- If a clause of `JointMarkSupply` turns out unsatisfiable on the R2 layout at some index or role, prove THAT (compiled) and
  report it; do not weaken the structure.
- Final message, first line: `CLOSED` only if `a3_on_jointR2` has an official exit 0; otherwise `REDUCED` with the exact
  remaining statements; "open rows of the H2 frame touched: A3 (open/closed)".
