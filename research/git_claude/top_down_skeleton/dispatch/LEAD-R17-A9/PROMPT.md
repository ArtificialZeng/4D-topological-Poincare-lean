# LEAD-R17-A9 — ledger row 8: give the frozen geometry record `Row3GeometryR32` its first actual inhabitant

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9`
- Module prefix `A9Y`; the accepted lane's namespace is `Poincare4D.A9X` (use `Poincare4D.A9Y` for new declarations).
  HARD TIME BOX: 120 minutes; final message by minute 115.
- The scope's environment is the accepted environment of A9 continuation 6
  (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont6`) plus your own `objects/` (the lead's
  import probe passed: `dev/probe/LeadImport.lean`, run 002).

## Direction

Ledger row 8 (Freedman 4.3–5.1, the reembedding) is a chain A9 → B4 → B5 → Theorems 4.1–4.5 → 5.1, and it starts from a
geometry record that is FROZEN but has NO inhabitant:

```lean
-- /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont4/source/A9XStatementsR32.lean, line 20
structure Row3GeometryR32 (Q : LevelTree) (S : SmoothStage Q 2) (B : BendNeighborhoodR32 Q) where …   -- FROZEN
```

Every leaf of the row quantifies over this record, so until it is inhabited on the actual pinned towers the whole row is
VACUOUS. Six runs of the last round left it as follows (read `cont6/HANDOFF.md` first, then `NONVACUITY.md` and
`LANE_STATUS.md` of the lane):

- The two actual pins are `positivePinnedR32` and `negativePinnedR32` (`cont4/source/A9XPositiveStationary4.lean`,
  `A9XNegativePin4.lean`), both `Row34R3.pinnedTower …`; canonical support `joinSupport` (`cont5`).
- PROVED on the pins: oriented atlases with compatibility and cover; full regular tori; the unique torus–core contact;
  core regularity in the strict depth-two disk and on strict right-arm regions; the crossing determinant at the child kink.
- NEGATIVE pin: `negativePinnedGeometryOfResidues` (`cont6/source/A9XGeometryResidues6.lean`) builds the record from exactly
  three residues — `JoinedCoreAttachingRegular`, `JoinedCoreStrictExteriorRegular` (`A9XAttachingResidue6`) and
  `JoinedCoreNoExteriorDoublePoints` (`A9XCrossingsReduction6`). The first is BLOCKED:
  `joinedCore_attaching_not_blockChart` proves that no chart of `SmoothStage.block_charts` covers an attaching-circle point,
  and the pinned stage is SELECTED BY `.some` from the existence theorem
  `Poincare4D.ParentCollarLead.smoothStageTarget_holds_nov18`
  (`/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_a2_nov18_smooth_stage/source/Nov18SmoothStageClosed.lean`;
  target `SmoothStageLead.smoothStageTarget`,
  `/Users/zeng/Lean4D-worktrees/integration/research/git_claude/lead_smooth_stage/source/SmoothStageTargets.lean`, line 223),
  whose statement says nothing about charts at the attaching circles.
- POSITIVE pin: `positivePinned_standardSource_geometry_empty` — with the standard source coordinates there is NO inhabitant
  (the literal core has a corner at the centre); `positivePinnedGeometryOfRechartedCore` builds the record from a full core
  immersion in OTHER source coordinates; `positiveGaugeChart` is a candidate source chart at the corner.

THE LEAD DECIDES: the negative block is an opaque-choice block (rule 3.4 of the common rules) and is resolved by
STRENGTHENING THE SUPPLIER, not by more analysis of the unknown choice. The construction inside the proof of
`smoothStageTarget_holds_nov18` builds its atlas from explicit seam (rim) charts; the existence statement merely forgets
them. Revision R2 of the supplier keeps the frozen structure `SmoothStage` and adds a certificate BESIDE it.

## Targets, in order

**T1 — the certificate (design, at most 30 minutes; write `DESIGN.md`).** State the smallest predicate
`A9Y.SeamRead (S : SmoothStage Q 2)` (name yours) that the proofs of `JoinedCoreAttachingRegular S a` and
`JoinedCoreStrictExteriorRegular S a` need: a chart of `S`'s smooth structure around each attaching-circle point whose read
of the two sides is the explicit seam formula (the readouts the lane already uses: literal disk read and cylinder read at
time one, `joinedCore_attaching_circle_actual`). Decide it from the two residues' definitions and from what the proof of
`smoothStageTarget_holds_nov18` really constructs — find the seam charts in that proof's dependencies before fixing the
wording. Both signs of the kink; ports of every index, not only the unary pins.

**T2 — the R2 supplier.** `A9Y.smoothStageWithSeamRead : ∃ S : SmoothStage Q 2, SeamRead S` under the hypotheses of
`smoothStageTarget_holds_nov18` (its exact statement form — copy the binders), PROVED from the same construction. This
theorem IS the non-vacuity fact of `SeamRead`. If the construction does not give the read you designed, change the design,
not the theorem's honesty: say precisely which read it gives.

**T3 — the R2 pins and the negative inhabitant.** `negativePinnedR32'`-style pins selected from T2 (new names with suffix
`R2`), the three residues on the R2 negative pin, and through `negativePinnedGeometryOfResidues` (or its port)
a CLOSED TERM `A9Y.negativePinnedGeometryR2 : Row3GeometryR32 negativeUnaryTower … …` (gate root; the frozen record type with
the R2 stage and the canonical `joinSupport`). Results of `cont2`–`cont6` that were proved on the OLD pins and that you use
must be re-proved on the R2 pins (rule 3.5) — prefer making them parametric in a stage `S` with `SeamRead S` so that both
pins are instances.

**T4 — the positive inhabitant, as far as the time allows.** The recharted core immersion on the R2 positive pin
(`positiveGaugeChart` at the corner, standard coordinates elsewhere, `CoreSourceStandardAt` at the two child centres and at
the torus contact, `core_regular`, `JoinedCoreNoExteriorDoublePoints`), then `A9Y.positivePinnedGeometryR2`.

## Boundary conditions of this lane

- Frozen, never edited: `Row3GeometryR32`, `BendNeighborhoodR32`, `SmoothStage`, `smoothStageTarget`, `joinSupport`, the
  rows 3–4 contract (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3`) and every accepted
  module. The certificate is a NEW predicate beside `SmoothStage`, never a new field of it.
- ONE canonical witness per sign: after this run the pins are the R2 pins. Do not prove anything further about the old
  `.some` pins, and do not exhibit the record on a model tower, a different `Q`, or a private stage.
- An inhabitant counts only as a CLOSED TERM of the exact frozen record type with an official exit 0. "The record follows
  from residues X, Y" is REDUCED. If the frozen record itself turns out unsatisfiable on an R2 pin (as the standard-source
  subtype was on the positive pin), prove THAT (compiled) and stop T3/T4 for that sign: the record then needs a revision,
  which is the lead's decision, not yours.
- Do not start B4, B5 or any later row-8 leaf.
- Final message, first line: `CLOSED` only if BOTH pinned inhabitants are closed terms; otherwise `REDUCED` with, per sign,
  "inhabitant: yes/no" and the exact remaining statements; "R2 supplier: PROVED / NOT BUILT".
