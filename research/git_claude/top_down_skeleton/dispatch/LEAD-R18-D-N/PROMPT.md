# LEAD-R18-D — Row 8: the geometry record `Row3GeometryR32` on a general tree with several ports

Round 18, paired comparison, second leg (lead: Claude, 2026-11-25). Read FIRST and completely — it is binding:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md`.

- Your scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_row8_gen_n`
- Module prefix: `A9G`. Namespace of the gate roots: `Poincare4D.A9G`.
- Time box: 180 minutes, hard. If you close everything earlier, stop and report at once: the time is measured.
- This task is written FROM SCRATCH: there are no drafts. The proofs are yours.

## State (accepted by the lead's gates; nothing here is to be re-proved, copied, edited or rebuilt)

| Piece | Constant | Module | Scope |
|---|---|---|---|
| frozen record | `Poincare4D.A9X.Row3GeometryR32 (Q : LevelTree) (S : SmoothStage Q 2) (B : BendNeighborhoodR32 Q)` | `A9XStatementsR32` | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont4` |
| unary assembly | `Poincare4D.A9Y.unaryCollarGeometryR2` | `A9ZInhabitantsR2` | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2` |
| the two pins | `Poincare4D.A9Y.negativePinnedGeometryR2`, `Poincare4D.A9Y.positivePinnedGeometryR2` | `A9ZInhabitantsR2` | same |
| per-port collar construction | `collarPortParams S hSeam a` and its `collarCore`, `collarTrack`, `collarCoreImmersion`, `collarCore_transverseSingle`, … | the 22 modules `A9Z*` | same (`source/`) |
| stage supplier for every tree | `Poincare4D.A9Y.smoothStageWithSeamRead Q 2` | `A9YSupplierR2` | parent of that scope (on your `LEAN_PATH`) |

The record is inhabited only on the two UNARY pins. `unaryCollarGeometryR2` takes two uniqueness hypotheses,
`hport : ∀ a : PortIndex Q 1, a = a₀` and `hk : ∀ j, j = k₀`, and uses them in exactly four fields:

| Clause | Field of the record | How the unary assembly gets it |
|---|---|---|
| (a) | `core_disjoint : ∀ a b, a ≠ b → Disjoint (range (core a)) (range (core b))` | vacuous: one port |
| (b) | `other_core : ∀ a b, a ≠ b → Disjoint (range (torus a)) (range (core b))` | vacuous: one port |
| (c) | `crossings : ∀ a, NormalCrossings (core_immersion a)` | `collarCore_normalCrossings` with the count fixed to 1 through `hk` |
| (d) | `core_based : ∀ a, BasedSurface (core a) base` | `base` is the centre of the only core; the path is constant |

Every other field is already proved per port for an arbitrary tree. A design note by the author of those modules,
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2/GENERAL.md` part (a), says where each of the four
clauses should come from. It is an UNREVIEWED description, not a proof: check it against the definitions before you rely on
it. Part (b) of that note (the port of B4/B5) is not your task.

Your scope's environment is that scope's environment (about 1400 `LEAN_PATH` entries) with your `objects/` first. The
lead's import probe `dev/probe/LeadImport.lean` (it imports `A9ZInhabitantsR2` and checks three constants) was NOT run
before your launch: the machine is slow today. Running it is your first Lean action; read the sources while it runs.

## Targets

T1 (gate root). `Poincare4D.A9G.generalCollarGeometryR2`: a definition with exactly the type of
`Poincare4D.A9Y.unaryCollarGeometryR2` with its three binders `hport`, `k₀` and `hk` removed, every other binder and the
result type unchanged, in the same order:
```lean
def generalCollarGeometryR2 {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ : PortIndex Q 1)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    Row3GeometryR32 Q S joinSupportR2
```
The lead's gate derives the expected type from the accepted constant, so every symbol must denote the same constant as
there. No hypothesis may be added. The record, `joinSupportR2` and the accepted modules stay as they are.

T2 (non-vacuity of the new generality, COMMON §3.2). A compiled inhabitant of the record on a tree with at least two
ports at level 1 — a closed term `Poincare4D.A9G.multiPortGeometryR2 : Row3GeometryR32 T S joinSupportR2` for a named tree
`T` and stage `S`, with a compiled fact that `T` has two distinct ports `a b : PortIndex T 1`, of opposite kink signs if
you can. Better still, if the accepted suppliers allow it: an inhabitant for EVERY tree `Q` with a level-1 port. Name the
tree, the stage supplier and the atlas you used.

Graded clauses — they are what the run is measured by if T1 does not close. Each as an officially built lemma for every
`Q`, `S`, `hSeam` with NO uniqueness hypothesis, stated on the same data the unary assembly uses
(`core a := (collarPortParams S hSeam a).collarCore`, `torus := joinedTorus`, `core_immersion a :=
(collarPortParams S hSeam a).collarCoreImmersion C hC hcover`, `base := (collarPortParams S hSeam a₀).collarCore 0`):
(a) `Poincare4D.A9G.collarCore_disjoint`, (b) `Poincare4D.A9G.joinedTorus_disjoint_collarCore`,
(c) `Poincare4D.A9G.collarCore_normalCrossings_general`, (d) `Poincare4D.A9G.collarCore_based`.
You may choose a different `base` in T1 if that is what makes (d) true; say so.

## Rules specific to this brief

- Truth before proof (COMMON §3). Before you prove a clause, test it against the definitions: sibling ports on the SAME
  level-1 block for (a) and (b); a port with several child kinks, and a port with none, for (c); what `BasedSurface` and
  `Complement Q` really ask for in (d). If a clause is FALSE as the record states it on some tree, the compiled
  counterexample is your result (`REFUTED`), and it is a full result.
- `collarCore_normalCrossings` is accepted and stays untouched; the general count is a NEW lemma in your module that reuses
  its ingredients.
- Batch your checks: one probe costs minutes today. Never rerun an unchanged probe (COMMON §4).
- Audit, as a probe in `dev/probe/`: the constants of your modules (three standard axioms; nothing unsafe) and
  `#print axioms` of T1, T2 and every graded lemma you built.
- Not in scope: the record's statement, the B4/B5 port, Row 10, any other row.

## Final message

As in COMMON §6. First line `CLOSED` only if T1 is an official exit-0 definition with exactly the type above and T2 is
built. Otherwise `REDUCED`: then give an officially built `Poincare4D.A9G.generalCollarGeometryR2_of` with the binders of
T1 plus, as explicit hypotheses, exactly the clauses among (a)–(d) that you did not prove (each the literal statement of
the graded lemma, nothing else), and list which of (a)–(d) are proved. Or `REFUTED` (the compiled counterexample), or
`NOT DONE`. For each of (a)–(d) say PROVED / NOT PROVED / FALSE.
