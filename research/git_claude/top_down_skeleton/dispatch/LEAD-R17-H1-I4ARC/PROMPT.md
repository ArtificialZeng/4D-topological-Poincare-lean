# LEAD-R17-H1-I4ARC — the last leaf of H1 improvement 4: attack it, prove it, close I4

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`
(note rule 2 on recursive definitions: a packet was sent back today for one `_unsafe_rec` constant).
You are a FRESH session: you wrote none of the statements below.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_arc`
- Module prefix `I4V`; namespace `Poincare4D.H1.Handle.I4V`. HARD TIME BOX: 120 minutes; final message by minute 115.
- The scope's environment sees every accepted I4 packet (the lead's import probe passed: `dev/probe/LeadImport.lean`,
  run 001) and the I5 library objects.

## Direction

I4's frozen conclusion `Poincare4D.H1.Handle.I4C.i4GeometryWR22 R` is, since today, ONE leaf away (gate AcceptR17I4R24OneLeaf):

```lean
-- /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_r24/source/I4UHomotopicHalfArc.lean
def I4U.I4HomotopicHalfArcLeaf (R : OriginalRealization U) : Prop := …                          -- line 174, UNREVIEWED
theorem I4U.i4GeometryWR22_of_homotopic_half_arc (R) : I4HomotopicHalfArcLeaf R → I4C.i4GeometryWR22 R   -- exact type gated
```

The leaf: on a tail `X` with `ConnectedStage2Core` and `Stage2FixedBandState R m n b₂ X`, for a base point `x₀` on
`frontierSide (minusSide n) X` and EVERY loop `δ` at `x₀` inside `X ∩ band R m b₂ ∩ sideSet U (minusSide n)`, there is ONE
half 1-handle subtraction site `S 0` (`placement = .half (minusSide n)`, `k = 1`), an open `O ⊇ (S 0).disk` with
`closure O ⊆ band R m b₂`, and a loop `δ'` path-homotopic to `δ` (in that same subspace) with image in
`frontier X ∪ (S 0).disk`. In words: every loop of the side part is homotopic to "frontier path · one neat arc · frontier
path". Read `…/lead_r17_h1_i4_r24/HANDOFF.md` and `TRUTH.md` first (its author's attack of the earlier R24 statements, the
`b₁ = b₂` trap and its repair `I4Stage2ConnectedHalfPrepLeafR2`, the invariant `FrontierRelPi1InBand`).

## Targets, in order

**T1 — ATTACK (at most 30 minutes). Output: `TRUTH.md`.** At least:
1. the constant loop and a loop inside `frontierSide`: a site must still exist — is there always room for one half arc
   with `closure O ⊆ band R m b₂` near `x₀`?
2. the BAND: is `band R m b₂` open or closed, and can `δ` touch its top or bottom level? The homotopy must stay in
   `X ∩ band ∩ sideSet` and the arc's neighbourhood inside the band — a perturbation of a loop that touches the band's
   boundary can leave it. Does `Stage2FixedBandState` give the room?
3. a `frontierSide` with several components (the hypothesis gives a connected FRONTIER, not a connected `frontierSide` —
   check which the leaf really has through `ConnectedStage2Core`), `δ` entering and leaving the frontier many times;
4. the subtype in which `Path.Homotopic δ δ'` is stated: is `δ'`, with image in `frontier X ∪ (S 0).disk`, a path of that
   subtype at all (is the site's core inside `X`, inside the side, inside the band)?
5. the two statements the leaf feeds — `I4U.I4Stage2ConnectedHalfPrepLeafR2` and the reduction
   `i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc`: one more independent look at the `∀ Res` clauses.
Verdict SURVIVES / FALSE with compiled evidence; a doubt you cannot settle is named, not rounded up.

**T2 — PROVE the leaf (gate root):**
`Poincare4D.H1.Handle.I4V.i4HomotopicHalfArcLeaf_holds (R : OriginalRealization U) : I4U.I4HomotopicHalfArcLeaf R`.
The accepted suppliers produce a half site from an arc REQUEST but say nothing about its homotopy class:
`I4C.exists_half_arcRequest_of_joined` (a request with prescribed open support `O` from `JoinedIn (X ∩ sideSet U s ∩ O) a b`),
`I4C.singleHalfOneSite_of_arcRequest` (a site with `S.disk ⊆ A.support`, through `H1I2.arcSiteLeaf_holds`),
`I4C.exists_inward_side_collar_path`, `I4C.push_side_path_into_interiorX` (module `I4CHalfCollar`), the path subdivision and
disk-straightening lemmas of `I4UPathSubdiv`, `I4UDisk1Straighten`, and the I5 single-circle germ approximation with its
retained homotopy (`i5InteriorCircleGermApproximationLeaf_holds`, scope
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/r6`). Two honest routes: (a) localise — a
support `O` in which every arc between the two end points is homotopic to the prescribed one (then `S.disk ⊆ O` suffices);
(b) rule 3.4 — the site is an opaque choice, so a homotopy statement about it needs a STRONGER supplier: an arc-site lemma
that returns the homotopy to the requested path, proved from the same construction as `arcSiteLeaf_holds`. Choose by what
the existing proofs actually give; say which.

**T3 — CLOSE I4 (gate root):**
`Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds (R : OriginalRealization U) : I4C.i4GeometryWR22 R` — one line from T2.

If T1 refutes the leaf: compile the refutation, repair under rule 3.5 with the reduction to the frozen `i4GeometryWR22`
re-proved, and prove the repaired leaf.

## Boundary conditions of this lane

- Frozen, never edited: `i4GeometryWR22`, the R23 and R24 statements, `I4HomotopicHalfArcLeaf`, `HandleSiteR2`,
  `ArcRequest`, and every accepted module (`I4C…`, `I4D…`, `I4S…`, `I4T…`, `I4U…`, the I2 and I5 scopes).
- The object is the arbitrary `R : OriginalRealization U`; a gate root carries no added hypothesis.
- The I3 leaf belongs to another session (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3`).
- Final message, first line: `CLOSED` only if `I4V.i4GeometryWR22_holds` has an official exit 0 — "I4 open leaves: 1 → 0";
  otherwise `REDUCED` or `REFUTED` with the exact remaining statement.
