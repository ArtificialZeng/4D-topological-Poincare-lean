# Handoff CX-KAN-PULLBACK-COMPARISON

Proof commit: `f5c4cd909a4261f6d9ba12d3b05eac288da1804b`.
Author: Codex `/root/boundary_consumer_packet`.
Status: AUTHOR_COMPILED_CANDIDATE, independent assembled-milestone review pending.

## Completed exact obligation

`LashofKanPullbackComparison.exists_pullback_homotopy_equivalence` proves that
the literal strict `pullback.map p g p' g' a b c sqA sqB` has an actual inverse
and both original `SSet.Homotopy`s. `comparisonGoal` proves the initially
compiled exact contract, rather than replacing it with a weaker statement.

Inputs: six original Kan simplicial sets; actual fibrations on `p : A ⟶ C`
and `p' : A' ⟶ C'`; actual inverse maps and two homotopies for each of `a,b,c`;
and the two original commuting squares. No fibration on `g/g'`, no Quillen
ModelCategory/right-properness theorem, no pullback Kan assumption, and no
desired inverse or comparison conclusion is added as an input.

The proof has two substantive parts. `exists_right_inverse` uses the genuine
Lashof comparison to preserve the chosen bottom homotopy exactly.
`reflects_homotopy` uses mapping-groupoid full/faithfulness and actual
`KanExactEdge` correction before strict gluing. Applying this reflection to
the precomposed right inverse homotopy supplies the actual left inverse.
It works for every simplicial parameter object, with no finite-parameter limit.

## Actual build and usage

All five new modules compiled under official Lean 4.35.0. Final receipts:
zero errors/warnings; 14 public axiom queries, only
`propext`, `Classical.choice`, `Quot.sound`. Exact source/command/log information
is in `author-verification.json`; no inherited library was recompiled.

Add this directory's `objects/` to the inherited `LEAN_PATH`; import
`KanPullbackComparison`. Assemble each input as
`InverseData.mk inverse leftHomotopy rightHomotopy`.
The unpacked terminal returns an inverse with both `Nonempty` homotopies.

The next actual consumer is higher-handle closed-overlap descent. It still
needs the real original differential comparisons of both halves and their
equator, the true restriction fibrations, and transport through the proved
original `IsPullback` squares. This generic theorem does not assert those
geometric inputs, global smoothing, DET, or final Poincare completion.

The original hemisphere/equator geometry remains exclusively with
`actual_boundary_rlp`. No existing mathematics, task queue or other worker's
files were edited. Failed exploratory compile logs remain local history and
are not counted as successful proof evidence. No public push occurred.
