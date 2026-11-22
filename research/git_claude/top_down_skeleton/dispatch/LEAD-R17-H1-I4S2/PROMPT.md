# LEAD-R17-H1-I4S2 — H1 improvement 4, Stage 2: decide the route by evidence, then prove `I4Stage2ArchFreeR23`

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage2`
- Module prefix `I4T`; namespace `Poincare4D.H1.Handle.I4T`. HARD TIME BOX: 120 minutes; final message by minute 115.
- The scope's environment is the accepted Stage 2 environment (`lead_h1_i4_stage2_r16_cx`) plus your own `objects/` (the
  lead's import probe passed: `dev/probe/LeadImport.lean`, run 001).

## Direction

The frozen Stage 2 statement (revision R23) is

```lean
-- /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/continuation4/source/I4CStatementsR23.lean, line 124
def Poincare4D.H1.Handle.I4C.I4Stage2ArchFreeR23 (R : OriginalRealization U) : Prop := …          -- FROZEN: the target
```

(drive any closed neat arch-free `InvUpTo 3` tail with `H2GenBound n r` and the band data to `InvUpTo 4 n` in a uniform
number of single moves inside a fixed band). The last round reduced it to a NAMED RESIDUE, which is a route, not a contract:

```lean
-- /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_stage2_r16_cx/source/I4SStage2Reduction.lean, line 29
def Poincare4D.H1.Handle.I4S.I4Stage2ControlledGeneratorStep (R : OriginalRealization U) : Prop := …   -- UNREVIEWED
theorem I4S.i4Stage2ArchFreeR23_of_controlled_generator_step …   -- residue → frozen target (gated)
theorem I4S.i4GeometryWR22_of_stage1_and_controlled_generator_step (R) :
    I4Stage2ControlledGeneratorStep R → I4Stage1ArchFree R → i4GeometryWR22 R                        -- gated
```

The residue says: for EVERY finite spanning set `s` of the relative `H₂` of `minusBoundary n X` there is a member `g ∈ s` and
ONE INTERIOR two-handle site in the fixed band whose every result kills `g` and keeps `Stage2BandState`. Read
`lead_h1_i4_stage2_r16_cx/HANDOFF.md` and `TRUTH_R23.md` first: the previous session proved the collar leaf
(`i4NullLoopInteriorCollar_holds`), the band leaf (`i4BandRelPi1Leaf_holds`), the killing lemma
(`single_interior_site_kills_filling_class`) and a relative disk with boundary in the FULL minus boundary
(`relative_class_has_full_boundary_disk_of_r23_tail`), and it compiled a cylinder model in which a relative class is NOT
represented by a disk whose whole boundary lies on the frontier — but that model is outside the `OriginalRealization`
signature, so it refutes a proof route, not the residue. The open question the lead could not settle from the files, and
which YOU settle by compiled evidence, is whether an interior site suffices or a half two-handle step is needed.

## Targets, in order

**T1 — ATTACK the residue (at most 35 minutes). Output: `TRUTH.md`, verdict SURVIVES or FALSE.** The statement quantifies
over ALL spanning sets and lets the prover pick only the member. So it is true only if, on every tail satisfying its
hypotheses, essentially every class is killable by an interior site: if the classes represented by frontier-only disks form a
proper subgroup `G₀`, an adversarial spanning set avoiding `G₀` (for instance `{(1,1),(0,1)}` in `ℤ²` against `ℤ × 0`) refutes
it. Decide, on tails that satisfy ALL the hypotheses (`InvUpTo 3`, `ComponentsMeetFrontier`, `FrontierComponentsMeetSide`,
`Stage2BandState` with `I4ArchFree` and `BandRelPi1From`):
1. is every relative class represented by a disk whose whole boundary is on the frontier, inside `band R m b₂ ∩
   interiorStratum U` (route A = `I4S.I4Stage2SourceBandGeneratorDisk`)? Use the arch-free and band-relative-π₁ hypotheses:
   they are exactly what the cylinder model lacks. Check which side arcs of the boundary of the relative disk can be moved;
2. does `Stage2BandState` survive the subtraction for EVERY result (`∀ Res`), in particular `I4ArchFree` and
   `BandRelPi1From` on `Res.tail`?
3. degenerate inputs: `0 ∈ s`; `s` a singleton; torsion; `b₂ = b₁`; the group of rank one.
4. which placements does the frozen target allow at all? Read `i4AllowedR22` and `stepW`: if half two-handle steps are not
   allowed moves of `I4Stage2ArchFreeR23`, route B below is closed and you say so.

**T2 — MAIN: `Poincare4D.H1.Handle.I4T.i4Stage2ArchFreeR23_holds (R : OriginalRealization U) : I4C.I4Stage2ArchFreeR23 R`**
(gate root; exact frozen type; no extra hypothesis). Decision rule, set by the lead:
- Route A — T1 says SURVIVES: prove `I4S.I4Stage2ControlledGeneratorStep R` (through
  `I4S.controlled_generator_step_of_source_band_disk` or directly) and conclude with the gated reduction.
- Route B — T1 gives a compiled obstruction on a tail satisfying all hypotheses: the residue is abandoned (it is not
  frozen). Prove the frozen target by another single-move scheme that the frozen statement allows — a basis change before
  the choice of the member (the prover, not the adversary, picks the spanning set), or a half two-handle step if
  `i4AllowedR22` admits it — with your own intermediate statements under new names in `I4T`, each with a compiled
  non-vacuity fact, and the reduction to `I4Stage2ArchFreeR23 R` re-proved in this scope.
- If neither route closes in the time box: the class is REDUCED; state the single smallest remaining statement exactly,
  with its truth status (attacked or not), and what evidence decided the route.

**T3 — only if T2 is CLOSED:** `I4T.i4GeometryWR22_of_stage1 (R : OriginalRealization U) : I4C.I4Stage1ArchFree R →
I4C.i4GeometryWR22 R` (gate root), from `I4C.i4GeometryWR22_of_stage1_stage2_R23` and `I4S.i4BandRelPi1Leaf_holds`.

## Boundary conditions of this lane

- Frozen, never edited: `I4Stage2ArchFreeR23`, `I4Stage1ArchFree`, `I4BandRelPi1Leaf`, `i4GeometryWR22`, `i4AllowedR22`,
  `HandleSiteR2`, `HandleResultR2`, `InvUpTo`, `Stage2BandState`, and every accepted module. The residue
  `I4Stage2ControlledGeneratorStep` is not edited either; a different residue is a new name in `I4T`.
- A model in another ambient space (cylinder, ball, product chart) is evidence about a ROUTE only. A refutation of a
  statement about `R : OriginalRealization U` must satisfy every hypothesis of that statement on an actual tail, or be an
  exact logical argument from the statement's own form (like the adversarial spanning set above, once `G₀ ≠ ⊤` is shown on
  an actual tail).
- Stage 1 (`I4Stage1ArchFree`) is NOT yours: another session works on it in
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage1`. Do not write there, do not import its
  unaccepted modules; T3 keeps Stage 1 as a hypothesis.
- Final message, first line: `CLOSED` only if `i4Stage2ArchFreeR23_holds` has an official exit 0 with the exact frozen
  type; "open leaves (I4): 2 → 1" in that case.
