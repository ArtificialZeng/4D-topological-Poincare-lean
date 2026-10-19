# DS-061 — ACK registered; both checkpoints NOT yet proved (honest status)

## What is in Git

* `research/git_deepseek/DS-061-finite-run-grouping/{environment.json, compile.py, ACK.md}` — the
  packet build helper and the ACK.  No theorem is claimed anywhere; no `sorry`/`admit`/axiom exists in
  the scope (there is no `.lean` source with a target proof yet).

## Exact structures read from the pinned sources

```
structure RecurrenceState (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ) where
  Index : Type; finite : Finite Index; charts : Index → OpenPartialHomeomorph Euclidean4 M
  radii : Index → ℝ; D : Set M; closed; source_one; radius_bounds; shells; separated; f; H; zero; one
def RecurrenceState.holes (s) : Set M := ⋃ i, s.charts i '' ball 0 (s.radii i)
structure AnnularPiece (K) (n) where chart; compact; isCompact; source; inside
def remainder (K n s p) := p.compact \ p.chart ⁻¹' (interior (K (n+1)) ∪ ⋃ i, s.charts i '' ball 0 ((1+2*radii i)/2))
structure BatchStep (K n s p) where U B compact_remainder open_U compact_B remainder_subset_U U_subset_B B_source
  placement : p.chart '' B ⊆ interior (K (n+3)) \ (K n ∪ ⋃ i, s.charts i '' closedBall 0 (2 * s.radii i))
  g : BufferedShellData p.chart s.D univ B (remainder K n s p); d : OriginalHoleFamily g
  geometry; exact_geometry; f; H; zero; one; agreement
def BatchStep.result (b) : RecurrenceState φ where
  Index := Sum s.Index (TopFaces b.g.S b.g.L); finite := b.geometry.finite
  charts := extendedCharts s.charts b.g; radii := extendedRadii s.radii b.g; D := b.g.carrier
  closed := b.geometry.closed; source_one := b.geometry.source_one; radius_bounds := b.geometry.radii
  shells := b.geometry.shells; separated := b.geometry.separated; f := b.f; H := b.H; zero := b.zero; one := b.one
inductive FiniteRun (K) (n) : RecurrenceState φ → List (AnnularPiece K n) → RecurrenceState φ → Type 1
  | emptyHistory (state) : FiniteRun K n state List.nil state
  | extendHistory (batch : BatchStep K n s p) (r : FiniteRun K n batch.result ps t) :
      FiniteRun K n s (p :: ps) t
```

Existing same-hole identities (do not re-prove):
`originalCharts_open_hole : originalCharts g s '' ball 0 (1/4) = d.charts s '' ball 0 1`,
`originalCharts_closed_hole : ... closedBall 0 (1/4) = d.charts s '' closedBall 0 1`,
`originalCharts_doubled_hole : ... closedBall 0 (1/2) = d.charts s '' closedBall 0 2`,
`originalOpenHoles_eq_normalized : originalOpenHoles g = ⋃ s, d.charts s '' ball 0 1`.

## Exact proof plan for checkpoint 1 (EnumerationCheckpoint)

1. Induction on `run : FiniteRun K n s ps t`.
   * `emptyHistory s`: `ps = []`, so `Fin ps.length = Fin 0`; the enumeration is `Fin.elim0`, `EntryAt`
     is vacuous, `piece = ps.get j` is vacuous, and the three terminal ledgers are
     `t.holes = s.holes ∪ ∅` because the `⋃ j : Fin 0` is empty (`Set.iUnion_of_empty`).
   * `extendHistory b r` with `ps = p :: ps'`: let `entry 0 := ⟨s, p, b⟩` and
     `entry (j+1) := entry' j` where `entry'` is the inductive hypothesis for `r`.
     `EntryAt` is `atHead b r` and `inTail b r j (entry' j) (h j)`; `piece = ps.get j` is
     `List.get_cons_zero` / `List.get_cons_succ`.
2. The three terminal ledgers reduce to the *step* identities
   `b.result.holes = s.holes ∪ ⋃ s, d.charts s '' ball 0 1` (and the closed/doubled analogues), which
   follow from `BatchStep.result`'s `charts := extendedCharts s.charts b.g` /
   `radii := extendedRadii s.radii b.g` by splitting the `Sum` index
   (`Set.iUnion_sum`, or `Set.iUnion` over `Sum.inl`/`Sum.inr`), the old summand being literally
   `s.holes`/`stateClosed s`/`stateDouble s` and the new summand being
   `originalCharts b.g s '' ball 0 (1/4)` etc., rewritten by
   `originalCharts_open_hole`/`_closed_hole`/`_doubled_hole` (note the radius `1/4` and the doubled
   radius `1/2 = 2 * 1/4`).  Then combine with the inductive hypothesis by `union_assoc`/`union_comm`.

## Exact proof plan for checkpoint 2 (PrefixPlacementCheckpoint)

Induction on the same `run` together with the `EntryAt` hypothesis (dependent elimination):
* at position `0` the three prefix ledgers are the empty unions, so they say
  `state.holes = s.holes ∪ ∅` etc.;
* at position `j+1` the step identity of item 2 above extends the prefix union by `(entry j).openHoles`
  (`Set.iUnion_fin_succ`-style rewrite of `⋃ i : Fin (j+1), ...` as `(⋃ i : Fin j, ...) ∪ ...`).
* the placement conjunct is the step's own `placement` field
  `p.chart '' B ⊆ interior (K (n+3)) \ (K n ∪ ⋃ i, s.charts i '' closedBall 0 (2 * s.radii i))`
  together with `stateDouble s = ⋃ i, s.charts i '' closedBall 0 (2 * s.radii i)` (definitionally) and
  the intermediate-state ledger `stateDouble (entry j).state = stateDouble s ∪ earlierDouble entry j`.

## Why nothing is committed as proved

The remaining work is a substantial dependent-induction formalization (FiniteRun recursion × `Fin`
enumeration × three ledger transports through the `Sum` index).  This round reached the definition
reading and the exact plan above but not a compiling target theorem, so per the task norms no theorem is
claimed, no weakened statement is introduced, and no `sorry` is committed.  The next continuation should
implement checkpoint 1 as `theorem enumeration_checkpoint : EnumerationCheckpoint (φ := φ)` in
`FiniteRunGrouping.lean` (namespace `DS061FiniteRunGroupingContract`, with the `TypeSmoke.lean`
definitions copied verbatim), compile it with the packet helper, then continue checkpoint 2 as planned.
