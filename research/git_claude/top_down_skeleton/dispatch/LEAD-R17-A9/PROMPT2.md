# LEAD-R17-A9 — continuation 2: the lead's decisions on your report; now the two inhabitants as closed terms

Your first run was accepted (gate AcceptR17A9SupplierR2: 15 modules; `smoothStageWithSeamRead`, the R2 pins, the two
refutations). The common rules still bind:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2`
  (nested, created by the lead; its environment sees the parent's objects; import probe `dev/probe/LeadImport.lean`, run 001,
  passed). The parent scope `…/lead_r17_a9` is now accepted and READ-ONLY.
- Module prefix `A9Z` (no name of a parent module); namespace `Poincare4D.A9Y` may be continued. HARD TIME BOX: 120 minutes;
  final message by minute 115.

## Decisions of the lead

1. **The R2 supplier and pins are ADOPTED.** `A9Y.smoothStageWithSeamRead`, `positivePinnedR2`, `negativePinnedR2` are the
   canonical stage supplier and pins of row 8; the opaque `.some` pins are retired. Nothing further is proved on them.
2. **Negative pin: your option N1, with one change of method.** `SmoothStage` and its supplier stay frozen (N2 is rejected).
   The frozen record `Row3GeometryR32 Q S B` is parametric in the support `B`, and every downstream statement of R3.2
   (`a9TargetR32`, `CapInteriorSmoothingTargetR32`, `ParallelCapWhitneyPairingTargetR32`, `torusCompressionBridgeTargetR32`,
   `Row3WhitneyDualR32`) takes `B` as an implicit parameter. So the support is the SUPPLIER's choice — and it was chosen by
   decree three times and was too small three times. This time it is DERIVED: build the tracks first, then define
   `joinSupportR2` as an explicit closed set that contains where they move.
3. **Positive pin: replacing cont5's `joinedCore` is authorized.** It is a construction, not a frozen object.

## Targets, in order

**T0 — two short facts about the support (at most 15 minutes; `SUPPORT.md` and one module).**
(a) Monotonicity: `A9Y.Row3GeometryR32.mono` — from `E : Row3GeometryR32 Q S B`, `∀ a, B a ⊆ B' a` and `∀ a, IsClosed (B' a)`, a
term of `Row3GeometryR32 Q S B'` with the same core, track and tori. (`core_track_fixed` is the only field that mentions `B`
besides `bend_closed`; check that this is really so.)
(b) Who constrains `B`: list every accepted statement downstream of the record — in `cont4/source/A9XStatementsR32.lean` and
in the rows 3–4 contract `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3` (R3, R3.1) — that
mentions `B`, `core_track_fixed` or `core_track_stationary`, and say what each needs of the support. If NOTHING constrains
it, say so plainly: the lead needs to know whether a small support has any mathematical use downstream.

**T1 — the negative inhabitant (gate root, a CLOSED TERM):**
`Poincare4D.A9Y.negativePinnedGeometryR2 : Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2`
with `joinSupportR2 : BendNeighborhoodR32 Q` ONE definition for every tree, port and sign (it may depend on the sign of
the port), closed, containing the old `joinSupport`. The negative core track follows `collarReal true` across `‖z‖ = r`
along the negative middle arc and blends to `actualExtendedCore` at positive depth, as you proposed; then `core_proper`,
`core_off_boundary`, the immersion with `core_regular`, `crossings`, `core_based`, the torus fields, `single`. If the record is
unsatisfiable on the negative pin for EVERY closed support (not only the old one), prove that and stop T1: then the record
itself must be revised, and that is the lead's decision.

**T2 — the positive inhabitant (gate root, a CLOSED TERM):**
`Poincare4D.A9Y.positivePinnedGeometryR2 : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2`
by your plan (a)–(c): the revised track `posTrackR2` inside the support, the three-chart oriented source atlas with
`CoreSourceStandardAt` at the two child centres and at the torus contact, exterior injectivity, assembly. An inhabitant for
the old `joinSupport` transfers by T0(a).

**T3 — only if T1 and T2 are closed terms:** `GENERAL.md`, one page, no proof: what of the two constructions is per-port and
carries over to an arbitrary low-nonterminal tree with several ports of both signs, and which clauses of the record stop
being vacuous there (`core_disjoint`, `other_core`). The real supplier leaf of row 8 is the record for EVERY such tree; the
pins are only its two test instances.

## Boundary conditions of this lane

- Frozen, never edited: `Row3GeometryR32`, `BendNeighborhoodR32`, `SmoothStage`, the R3.2 statements, `SeamRead`,
  `smoothStageWithSeamRead`, the R2 pins, and every accepted module (cont2–cont6 and your first run).
- An inhabitant counts only as a closed term of the exact frozen record type with an official exit 0. Anything that still
  takes a hypothesis is REDUCED, and the hypothesis is named.
- ONE support definition and ONE pin per sign. No inhabitant on a model tower, on another stage, or with a private support.
- Do not start B4, B5 or any later row-8 leaf.
- Final message, first line: `CLOSED` only if BOTH T1 and T2 are closed terms; otherwise `REDUCED` with, per sign,
  "inhabitant: yes/no" and the exact remaining statements, and the answer to T0(b) in one line.
