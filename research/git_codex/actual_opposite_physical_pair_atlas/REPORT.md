# Actual opposite physical relative pair atlas

Task `CX-ACTUAL-OPPOSITE-PHYSICAL-PAIR-ATLAS`. This is a new proof-author packet,
not a continuation of the author's earlier independent collar review. The new
mathematics requires independent review by another engineer. Both mathematical
sources compiled on their first official Lean4.35.0 run with empty logs. The
ONE final all-owned audit passed ALL14 declarations with only
`propext`, `Classical.choice`, and `Quot.sound` and rejected owned axioms,
unsafe, partial and implementedBy declarations.

## Actual terminal and original objects

Namespace `Poincare4D.ActualOppositePhysicalPairAtlas`; import
`ActualOppositePhysicalPairAtlas`. The exact terminal is
`exists_actual_opposite_physical_pair_atlas (F : CofinalFamily R) (n : ℕ)`.
Its only explicit inputs are ANY already selected original F and original n.
The side is literally DS158's

```
C = oppositePhysicalTail F n = closure ((physicalTail F (n+1))ᶜ).
```

The theorem supplies all three branches of a complete relative frontier pair
atlas, with precisely the original fixed model types:

- Away from both physical ends: `ℝ × (Fin 4 → ℝ)`, membership in C iff first
  coordinate ≤ 0, and both literal bottom/top ranges avoided.
- At the bottom: `((ℝ × (Fin 3 → ℝ)) × Ici (0:ℝ))`, membership in C iff first
  real normal ≤ 0, literal bottom membership iff the independent final halfline
  clock is zero, and the top range avoided.
- At the top: the same fixed boundary model, literal top iff the final clock
  is zero, and the bottom range avoided.

Every actual point of `frontier C` is covered by the applicable branch.
There is no assumed chart, boundary law, frontier equality, collar, regularity,
compactness or desired opposite-side atlas in the terminal input list.

The actual proof fixes `D := F.stage (n+1)` and `Q := physicalRefinement D`.
It calls the existing complete original atlas on those exact D/Q; its Aplus
is definitionally `physicalTail F (n+1)`. DS158's
`oppositePhysicalTail_frontier F n` transports each opposite-frontier point
to that same physical frontier. No new F, independently selected Q,
exhaustion, thinning or physical clock is introduced.

## Generic actual chart construction

`OppositePairChart` first proves `mem_closure_compl_iff`: for the whole actual
source of a chart `φ : OpenPartialHomeomorph (ℝ×Y) W` with original side A iff
normal≤0, the literal opposite closed side `closure Aᶜ` is iff normal≥0.
This follows from `closure_compl` and the already compiled
`LocalCutFrontierSlices.mem_interior_iff`; regular closedness or desired
opposite image is not assumed.

`negFirst` is the explicit continuous self-inverse homeomorphism
`(t,y) ↦ (-t,y)`. `oppositeChart` is the genuine existing `changeSource`
precomposition by that homeomorphism. The original chart target is exactly
unchanged and `oppositeChart_cut` proves the requested opposite membership
iff new normal≤0 on the entire actual source.

`negBoundaryFirst` is the explicit homeomorphism
`((t,y),s) ↦ ((-t,y),s)`. It fixes all fixed sup-slot coordinates and the final
physical factor literally. `oppositeBoundaryChart_cut` uses the existing
product associator only to apply the real-normal interior lemma. The final
chart retains the original parenthesization, target, and physical clock.
No Euclidean/sup-norm conversion or physical-clock sign reversal occurs.

In the actual three-branch proof the original atlas's whole-source bottom/top
formulas are evaluated at precisely the reversed-normal point. Their physical
clock and transverse values are unchanged, so both the zero-clock equivalence
and opposite-end avoidance transfer literally. The new side cut is supplied
by the generic lemma, rather than by negating an unproved outside membership
certificate.

## Provenance and actual compilation

- Original full all-frontier atlas: Codex internal source, assigned source
  commit `80ee53e3470294eb099e88d9fde520fbcb764a5f`.
- Actual physical-tail definitions: existing SAME `physicalRefinement` and
  `physicalTail` APIs, reused without changes.
- Actual opposite-side frontier identity: external DeepSeek DS158,
  `37fe72be98cd40166f1d7b5ac13d12215e740aab`, module
  `ActualOppositePhysicalFrontier`. Root reports actual primary003 and the
  necessary current-object Audit002 ALL16/std3 after a stale audit binding;
  this scope neither changed that source nor rebuilt it.
- Interior/zero-slice local theorem and fixed-coordinate `changeSource`:
  existing compiled dependencies, reused read-only.

Successful author receipts, all official Lean4.35.0:

| Receipt | Result |
|---|---|
| `OppositePairChart-001` | exit 0, empty log, source before=after |
| `ActualOppositePhysicalPairAtlas-001` | exit 0, empty log, source before=after |
| `Audit-001` | exit 0, ALL14/std3/safety, six explicit axiom queries |

The audit counts are 13 for `OppositePairChart` and 1 for the actual module:
10 named declarations plus 4 generated homeomorphism continuity proofs.
Source/object/command/log bindings are in the frozen local manifests and
receipts. This is author validation, not independent mathematical acceptance.
The inherited build driver does not record an environment hash at process
start; the packet records its freeze-time identity explicitly.

## Scope and next consumer

This closes the actual opposite-side relative pair atlas. Its next consumer
can construct honest closed one-sided patches of C inside the SAME
`actualBand F n`, then a finite marked cover and an actual outside Connelly
collar. Those results are not proved by this packet. DS158 owns the opposite
regular-closed/frontier/compact-cut facts; no such proof was duplicated here.

No outside collar, ambient bicollar, ambient extension, smooth rounding,
relative handle exchange, Whitney/DET, Casson standardness, proper product or
original Freedman/Poincaré completion is claimed. Only this packet was
written. No Git, Engine, UI, old review report, other author's source,
dependency object or synced source was modified.
