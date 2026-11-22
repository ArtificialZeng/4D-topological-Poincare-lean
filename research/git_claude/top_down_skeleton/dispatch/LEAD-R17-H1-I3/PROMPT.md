# LEAD-R17-H1-I3 — the last leaf of H1 improvement 3: attack it, then prove it

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3`
- Module prefix `I3V`; namespace `Poincare4D.H1.Handle.I3V`. HARD TIME BOX: 120 minutes; final message by minute 115.
- The scope's environment already sees the accepted I3 scopes (the lead's import probe passed:
  `dev/probe/LeadImport.lean`, run 001).

## Direction

H1 (the first frame of Freedman's §10 argument) has three open leaves; this is the one for improvement 3. I3 is reduced,
by gated theorems, to ONE statement:

```lean
-- lead_h1_i3_chain_r16/r6/linked/source/I3CConclusion6.lean (module I3CConclusion6)
Poincare4D.H1.Handle.I3C.i3GeometryW_of_linked_half_cut_update (R : OriginalRealization U) :
    I3U.LinkedHalfCutUpdateLeaf R → i3GeometryW R
-- the leaf: lead_h1_i3_cutupdate_r16/source/I3UHalfUpdate.lean, line 23 (module I3UHalfUpdate)
def Poincare4D.H1.Handle.I3U.LinkedHalfCutUpdateLeaf (R : OriginalRealization U) : Prop := …   -- FROZEN, UNREVIEWED
```

`LinkedHalfCutUpdateLeaf` is a direct two-move statement: for an exchange state `S` with `MarkedReads` and a boundary cut
`C`, a half exchange `M` on the prescribed arc, and after it an interior exchange `M'`, such that every result with
`InvUpTo 2` carries a state `S'` with `S'.complexity < S.complexity` and `MarkedReads`. It was written by one model at the end
of the last round and has NEVER been attacked. Its two predecessors were false: `HalfCutUpdateLeaf` (compiled refutation in
`lead_h1_i3_cutupdate_r16`, see `CUT_TRUTH.md`) and `HalfToInteriorBridgeLeaf` (`HALF_BRIDGE_TRUTH.md`,
`half_bridge_conflicts_with_opposite_side_obstruction`). Expect that this one may be false as well.

Read (in this order, only as far as needed), all under `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/`:
`lead_h1_i3_cutupdate_r16/LEAVES_I3_LINKED.md`, `HANDOFF.md`, `HALF_BRIDGE_TRUTH.md`, `CUT_TRUTH.md`,
`source/I3UHalfUpdate.lean`, `source/I3ULinkedLeaves.lean`; then `lead_h1_i3_chain_r16/LEAVES_I3.md`, `HANDOFF.md`,
`source/I3CExchangeMoves.lean`, `I3CExchangeState.lean`, `I3CExchangeSelection.lean`.

## Targets, in order

**T1 — ATTACK (at most 35 minutes). Output: `TRUTH.md` with the verdict SURVIVES or FALSE.** Test at least:
1. a state with `S.complexity = 0` that still admits a `BoundaryCut` (then `S'.complexity < S.complexity` is impossible:
   either such cuts cannot exist — prove it — or the result quantifier must be empty — say which);
2. the linked one-contour instance of `HALF_BRIDGE_TRUTH.md` (the old bottom obstruction survives the attachment and a top
   obstruction appears): does a state of strictly smaller complexity with `MarkedReads` exist after BOTH moves?
3. both sides and both mark sides; cuts with `C.a = C.d` or with an endpoint at an end of the parameter interval; a
   presentation with one disk and with several disks sharing the cut contour;
4. USELESSNESS: is the conclusion true only because `M.Result` is empty or `InvUpTo 2 n r.tail` never holds? Read how
   `i3GeometryW_of_linked_leaves` consumes the leaf and state whether its use needs a result to exist, and who supplies it
   (`handleNeatTargetR2_holds`, the I4 invariance theorems). A leaf that is true but unusable is reported as such.
Evidence is compiled probes or official modules, not prose. A model outside the `OriginalRealization` signature is NOT a
refutation of the leaf; it only refutes a proof route.

**T2a — if the leaf SURVIVES: prove it and close I3.**
- `Poincare4D.H1.Handle.I3V.linkedHalfCutUpdateLeaf_holds (R : OriginalRealization U) : I3U.LinkedHalfCutUpdateLeaf R`
- `Poincare4D.H1.Handle.I3V.i3GeometryW_holds (R : OriginalRealization U) : i3GeometryW R`
  (one line from `I3C.i3GeometryW_of_linked_half_cut_update`). These two are the gate roots; no extra hypotheses.
Material that is PROVED and importable: the interior update `I3U.linkedInteriorCutUpdateLeaf_holds`; the disk
general-position theorem `DGP.diskGeneralPosition_holds`; the anchored collar and contour-chart leaves of the chain scope;
`H1I2.arcSiteLeaf_holds`; `handleNeatTargetR2_holds`; the I5 library (70 staged modules, see
`lead_h1_i5_chain_r16_cx/r6/STAGING.md`). Find what you need with `grep -n` inside those scopes' `source/` directories.

**T2b — if the leaf is FALSE:**
1. the compiled refutation (official module) on an input that satisfies ALL hypotheses of the leaf;
2. a repaired leaf under a new name `I3V.LinkedHalfCutUpdateLeafR2`, with a compiled non-vacuity fact on the actual
   initial state (`original_singleton_produces_initial_linked_state` gives one) and the reason the old counter-instance no
   longer applies;
3. the consuming reduction RE-PROVED on it: `I3V.i3GeometryW_of_linked_half_cut_updateR2 (R) : LinkedHalfCutUpdateLeafR2 R →
   i3GeometryW R` (the frozen `i3GeometryW` and the scheduler definitions stay untouched; you may write a new scheduler);
4. then prove the R2 leaf as far as the time allows.
With 1–3 the repair is READY FOR ADOPTION; without 3 it is only PROPOSED.

## Boundary conditions of this lane

- Frozen, never edited: `i3GeometryW`, `LinkedHalfCutUpdateLeaf`, `ExchangeState`, `ExchangeGeometry.MarkedReads`,
  `HalfExchange`, `InteriorExchange`, `BoundaryCut`, `InteriorCutCircle`, `InvUpTo`, and everything else in the accepted scopes.
- The object is the arbitrary `R : OriginalRealization U` of the statement — no added hypothesis on `R`, `U`, `m`, `b`, `n`,
  `X`, `N`, `S` or `C`. A theorem with an added hypothesis is REDUCED, and the hypothesis is named in the final message.
- The other two H1 leaves (I4 Stage 1, I4 Stage 2) are worked on by two other sessions in
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage1` and `…_stage2`. Do not write there and do not
  import their unaccepted modules.
- Final message, first line: `CLOSED` only if `i3GeometryW_holds` has an official exit 0; "open leaves: 1 → 0" in that case,
  otherwise the exact count and names.
