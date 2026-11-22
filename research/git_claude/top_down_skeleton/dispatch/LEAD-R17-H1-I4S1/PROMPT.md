# LEAD-R17-H1-I4S1 — H1 improvement 4, Stage 1: close `I4Stage1ArchFree`

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage1`
- Module prefix `I4D` for every NEW module; namespace `Poincare4D.H1.Handle.I4C` may be continued (the drafts live in it).
  HARD TIME BOX: 120 minutes; final message by minute 115.
- The scope's environment is the accepted `continuation5` environment of the I4 chain plus your own `objects/` (the lead's
  import probe passed: `dev/probe/LeadImport.lean`, run 001).

## Direction

I4 (H1 improvement 4) is reduced by the gated theorem

```lean
-- /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/continuation4/source/I4CReductionR23.lean
Poincare4D.H1.Handle.I4C.i4GeometryWR22_of_stage1_stage2_R23 (R : OriginalRealization U) :
    I4Stage1ArchFree R → I4BandRelPi1Leaf R → I4Stage2ArchFreeR23 R → i4GeometryWR22 R
```

to three statements frozen in `continuation4/source/I4CStatementsR23.lean` (revision R23). `I4BandRelPi1Leaf R` is PROVED
(`Poincare4D.H1.Handle.I4S.i4BandRelPi1Leaf_holds`, scope `lead_h1_i4_stage2_r16_cx`). `I4Stage2ArchFreeR23` belongs to
another session of this round. YOURS is Stage 1:

```lean
def I4Stage1ArchFree (R : OriginalRealization U) : Prop := …      -- I4CStatementsR23.lean, line 82 — FROZEN
```

State at the pause (`lead_h1_i4_chain_r16/HANDOFF.md`, read it first): 10 of 15 step theorems of "Stage 1.5" are built
officially in `continuation5/source/` (H₂ rank bounds, half 1-handle collar/arc/site, the strict decrease of the number of
components of `frontierSide`, preservation of `FrontierComponentsMeetSide`, band side-connectivity, `BandRelPi1From`
preservation helpers; `i4TunnelSeq_holds`, `i4CompactH1FG_holds`, `i4SingleMovePreservesInv3_holds` earlier). FIVE closing
files were written but NEVER BUILT: `continuation5/dev/wip/I4CBandRelPi1.lean`, `I4CStage15Pick.lean`, `I4CStage15Run1.lean`,
`I4CArchFreeStage15.lean`, `I4CStage15Assembly.lean` (696 lines together). They are drafts by another model: NOT BUILT, zero
credit, possibly wrong. Treat them as a plan to verify, not as a proof.

## Targets, in order

**T0 — quick truth check (at most 15 minutes).** R23 has been attacked once by an independent model
(`lead_h1_i4_stage2_r16_cx/TRUTH_R23.md` — read it). Add only what it lacks for Stage 1: a tail whose `frontierSide` is
already connected (zero steps: is the conclusion still satisfiable — `∃ b₁ r L₁` with `L₁ = 0`?); `h` larger than every level
the frontier meets; `n = 1`. One paragraph in `TRUTH.md`; if you find a real refutation, T1 becomes "refute and repair" under
rule 3.5 of the common rules.

**T1 — MAIN: `Poincare4D.H1.Handle.I4C.i4Stage1ArchFree_holds (R : OriginalRealization U) : I4Stage1ArchFree R`**
(gate root; exact frozen type; no extra hypothesis). Copy the five drafts into `source/` under NEW module names with prefix
`I4D` (for example `I4DBandRelPi1`), fix their imports, probe, repair, build officially, in dependency order:
`BandRelPi1` → `Stage15Pick` → `Stage15Run1` → `ArchFreeStage15` → `Stage15Assembly`. Where a draft's argument is wrong,
replace the argument — do not weaken the frozen statement and do not add hypotheses.

**T2 — the I4 conclusion modulo Stage 2:**
`Poincare4D.H1.Handle.I4C.i4GeometryWR22_of_stage2_R23 (R : OriginalRealization U) : I4Stage2ArchFreeR23 R → i4GeometryWR22 R`
(gate root). It needs `I4BandRelPi1Leaf R`. That is proved in the Stage 2 scope (`I4SBandRelPi1`, namespace `I4S`); to import
it, create a nested scope `asm/` with `mkscope_from.py`, base = your scope's `environment/environment.json`, extra = the
`objects` directory of `lead_h1_i4_stage2_r16_cx`, and run an import probe that both `I4SBandRelPi1` and your Stage 1 module
load together. If the two environments do not load together, do NOT re-prove the leaf: state the theorem with the hypothesis
`I4BandRelPi1Leaf R` (class REDUCED, hypothesis named as already proved elsewhere) and record the import conflict exactly.

**T3 — non-vacuity record (short).** For `i4Stage1ArchFree_holds`: which producer supplies an actual input (`X`, `N`, the
hypotheses `InvUpTo 3`, `ComponentsMeetFrontier`, the level conditions) — name the theorem (the I4 chain's HANDOFF lists
`exists_anchored_r23_realization`, `hcCompactLevelCollarsTarget_holds`, `handleNeatTargetR2_holds`), and say whether the
`iterProg` conclusion is consumed with at least one actual step somewhere.

## Boundary conditions of this lane

- Frozen, never edited: everything in `continuation4/source/I4CStatementsR23.lean` and `I4CReductionR23.lean`, and every module
  of `continuation3` … `continuation5` and of `lead_h1_i4_stage2_r16_cx`. Never build inside those scopes.
- Do not reuse the module names of the drafts (`I4C…`): a module in your `objects/` with the name of a library module shadows
  it. New names start with `I4D`.
- Stage 2 (`I4Stage2ArchFreeR23`, `I4S.I4Stage2ControlledGeneratorStep`) is NOT yours: another session works on it in
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage2`. Do not write there, do not import its
  unaccepted modules.
- Final message, first line: `CLOSED` only if `i4Stage1ArchFree_holds` has an official exit 0 with the exact frozen type;
  "open leaves (I4): 2 → 1" in that case.
