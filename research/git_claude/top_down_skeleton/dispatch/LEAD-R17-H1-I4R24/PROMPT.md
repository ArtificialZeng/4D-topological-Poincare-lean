# LEAD-R17-H1-I4R24 — H1 improvement 4 on revision R24: attack the new statements, close Stage 1 on R24, reduce I4 to ONE leaf

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_r24`
- Module prefix `I4U`; namespace `Poincare4D.H1.Handle.I4U`. HARD TIME BOX: 100 minutes; final message by minute 95.
- The scope's environment sees BOTH accepted packets of this round (the lead's import probe passed:
  `dev/probe/LeadImport.lean`, run 002): the Stage 1 closure (modules `I4D…`, scope
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage1`) and the Stage 2 route analysis (modules
  `I4T…`, scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage2`).

## Direction

I4's frozen conclusion is `Poincare4D.H1.Handle.I4C.i4GeometryWR22 R`. Two facts were gated today:

1. **Stage 1 on the old revision R23 is CLOSED**: `I4C.i4Stage1ArchFree_holds (R) : I4Stage1ArchFree R` (module
   `I4DStage15Assembly`). Its proof passes through a STRONGER theorem, `I4C.i4Stage1ArchFree_connectedFrontierSide`
   (module `I4DArchFreeStage15`, line 100): all R23 post-conditions plus
   `Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y))`.
2. **Stage 2 on R23 is obstructed for every uniform single-step scheme** (`I4T.any_batch_kill_mem_nullFrontier`,
   `I4T.exists_coprime_cyclic_rank_one`; read `lead_r17_h1_i4_stage2/HANDOFF.md` and the section "Continuation 2" of its
   `TRUTH.md` first). Its author proposed **revision R24, a connected-frontier split** (module `I4TTwoStepStage2`):

```lean
def I4T.I4Stage1ConnectedR24 (R) : Prop := …   -- R23 Stage 1 + Subsingleton (ConnectedComponents (frontier Y))
def I4T.I4Stage2ConnectedR24 (R) : Prop := …   -- R23 Stage 2 restricted to tails with connected frontier
theorem I4T.i4GeometryWR22_of_stage1_stage2_R24 (R) : I4Stage1ConnectedR24 R → I4Stage2ConnectedR24 R → i4GeometryWR22 R   -- gated
def I4T.I4Stage2ConnectedHalfPrepLeaf (R) : Prop := …   -- one batch of half 1-handles puts a class on a frontier-only disk
theorem I4T.i4Stage2ConnectedR24_of_half_prep_leaf (R) : I4Stage2ConnectedHalfPrepLeaf R → I4Stage2ConnectedR24 R        -- gated
```

THE LEAD DECIDES: R24 is the route for I4 — the frozen conclusion is unchanged, the assembly is re-proved, and R23's Stage 2
has no known proof scheme. But the three R24 statements were written by ONE session two hours ago and nobody else has looked
at them. You are that independent look; you did not write them, and you owe them no loyalty.

## Targets, in order

**T1 — ATTACK the three R24 statements (at most 30 minutes). Output: `TRUTH.md`, one verdict per statement.**
- `I4Stage1ConnectedR24`: is a CONNECTED frontier compatible with the other post-conditions on every admissible input —
  `Y \ band = X \ band`, `frontier Y ⊆ band R m b₁`, `InvUpTo 3`, `ComponentsMeetFrontier` — when `X` has several frontier
  components far apart, or a frontier component that does not meet the side at all? (R23 already asks
  `FrontierComponentsMeetSide`; check what forces it and whether T2's derivation really applies to EVERY input.)
- `I4Stage2ConnectedR24`: `∃ L₂` stands before `∀ Y`. The prime-product obstruction `exists_coprime_cyclic_rank_one` was
  aimed at disconnected frontiers; does a connected frontier really remove it? Test a tail whose relative `H₂` is cyclic of
  order a product of many primes with `H2GenBound n 1`: can `2·1` steps reach `InvUpTo 4`?
- `I4Stage2ConnectedHalfPrepLeaf`: `g = 0`; the empty batch `j = 0`; a class `g` that is ALREADY a frontier-only disk class;
  a class that is not in `NullFrontierSubmodule` (the case the leaf exists for) — after half 1-handles along the side, is
  the frontier still connected, is every frontier component still meeting the side, is `I4ArchFree` preserved FOR EVERY
  result (`∀ Res`)? Does `halfSubtractH2Equiv` transport `g` as the statement assumes? Is the disk required inside
  `band R m b₁ ∩ interiorStratum U` with `b₁ ≤ b₂` attainable when the class lives near the top of the band `b₂`?
Evidence is compiled (probes or official modules). A statement you cannot refute but find suspicious is reported as
SURVIVES with the open doubt named — do not round up to "true".

**T2 — Stage 1 on R24 (gate root):**
`Poincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds (R : OriginalRealization U) : I4T.I4Stage1ConnectedR24 R`, from
`I4C.i4Stage1ArchFree_connectedFrontierSide`: a connected `frontierSide` together with `FrontierComponentsMeetSide` should give
a connected frontier (a connected subset lies in one component; every component meets it). Prove exactly that, with the
definitions as they are — if `FrontierComponentsMeetSide` or `frontierSide` do not mean what this argument needs, say so and
find what the Stage 1 proof really gives.

**T3 — I4 reduced to ONE leaf (gate root):**
`Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf (R : OriginalRealization U) :
    I4T.I4Stage2ConnectedHalfPrepLeaf R → I4C.i4GeometryWR22 R`
from T2, `I4T.i4Stage2ConnectedR24_of_half_prep_leaf` and `I4T.i4GeometryWR22_of_stage1_stage2_R24`.

**T4 — only if T1 left `I4Stage2ConnectedHalfPrepLeaf` standing and time remains:** start its proof — the tools its
author names are `I4SPairedSquare` (the relative square with one frontier edge and one side edge),
`I4S.relative_class_has_full_boundary_disk_of_r23_tail`, the half 1-handle site suppliers of the Stage 1 packet
(`I4CHalfArc`, `I4CHalfCollar`, `I4CHalfPi0`, `I4CHalfMeetSide`), `I4C.i4SingleMovePreservesInv3_holds`,
`I4T.halfSubtractH2Equiv`. Build lemma by lemma; whatever is unfinished is NOT BUILT.

If T1 REFUTES a statement: compile the refutation, repair it under rule 3.5 with the assembly re-proved, and do T2/T3 on the
repaired statements.

## Boundary conditions of this lane

- Frozen, never edited: `i4GeometryWR22`, every R23 statement, the three R24 definitions (a repair is a new name in `I4U`),
  and every accepted module (`I4C…`, `I4D…`, `I4S…`, `I4T…`). Never build in the two accepted scopes.
- The object is the arbitrary `R : OriginalRealization U`; no added hypothesis in a gate root.
- The I3 leaf belongs to another session (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3`).
- Final message, first line: `REDUCED` with "I4 open leaves under R24: N" (1 if T2 and T3 are built: only
  `I4Stage2ConnectedHalfPrepLeaf`), or `REFUTED` naming the statement, or `CLOSED` only if `i4GeometryWR22` is proved with
  no hypothesis.
