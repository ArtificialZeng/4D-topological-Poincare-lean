# DS114: controlled filled-hull exhaustion

This is a bounded proof assignment, not an implementation or build. The exact requested Lean type is in `TASK_STATEMENT.lean.txt`. Produce a new compact exhaustion from the supplied original exhaustion and its proved five-clause control. Do not assume control of the new exhaustion, compactness of a desired hull, or a component certificate.

## Exact provider source (no location search needed)

`/Users/zeng/Lean4D-worktrees/codex/research/parallel_codex/proper_end_exhaustion/ControlledExhaustion.lean` is the source of `StepControl`. It is NOT a DS113-owned file. The root hull source directory is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/filled_compact_hull/`. Use `compact_environment.json` from that root directory (including helper/DS113 objects) then append missing endpoint environment paths as specified in PROMPT.txt.

## Imports and verified APIs

Use `import FilledHullCompact`, `import ControlledExhaustion`, and `import Mathlib.Topology.Compactness.SigmaCompact`. Namespaces are `Poincare4D.FilledCompactHull` and `Poincare4D.ProperEndExhaustion`.

The actual root sources are [FilledHullDefs.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/filled_compact_hull/FilledHullDefs.lean) and [FilledHullCompact.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/filled_compact_hull/FilledHullCompact.lean). Available APIs:

- `isCompact_filledHull (hK : IsCompact K)` requires `[T2Space W] [LocallyConnectedSpace W] [ConnectedSpace W] [WeaklyLocallyCompactSpace W]`.
- `subset_filledHull K : K ⊆ filledHull K`.
- `component_after_filling (hx : x ∈ (filledHull K)ᶜ)` gives exact equality with the old complement component.
- `component_after_filling_noncompact hx` gives noncompact ambient closure of that same surviving component.
- `mem_compl_filledHull_iff` gives the exact surviving-point criterion. `filledHull_mono` and idempotence are also available, but are not necessary for the main recursion.

From Mathlib's [SigmaCompact.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Topology/Compactness/SigmaCompact.lean:323), use `E.isCompact n`, `E.subset h`, `E.subset_interior_succ n`, `E.exists_mem x`, and critically `E.exists_superset_of_isCompact hs : ∃ n, s ⊆ E n`. A `CompactExhaustion` constructor has fields `toFun`, `isCompact'`, `subset_interior_succ'`, `iUnion_eq'`.

## Concrete recursion and proof obligations

For each index t, apply `E.exists_superset_of_isCompact` to the proved compact `filledHull (E t)`, obtaining m(t). Set j(t)=max t m(t), k(0)=0, and k(n+1)=j(k(n))+1. Then k is strictly increasing, n≤k(n), and cofinal. Define E'(n)=filledHull(E(k(n))).

At step n put j=j(k(n)). The essential sandwich is

```text
E'(n) ⊆ E(j),       E(j+1)=E(k(n+1)) ⊆ E'(n+1).
```

The first inclusion uses absorption and `E.subset`; the second is `subset_filledHull`. Obtain interior nesting by
`E'(n) ⊆ E(j) ⊆ interior(E(j+1)) ⊆ interior(E'(n+1))`.
Compactness comes from `isCompact_filledHull`. Coverage follows from n≤k(n), hence E(n)⊆E'(n), and `E.exists_mem`. Return this domination explicitly.

Apply the OLD `hcontrol j`, not `hcontrol (k n)`. Prove the elementary variance lemma in the statement file: StepControl is antitone in its first compactum and monotone in its second. For both whole homotopies, a point outside the larger new second compactum is outside the old second one; old avoidance of the old first compactum implies avoidance of its smaller new first compactum. For each of the THREE loop clauses, pass the same loop to the old clause after weakening its avoidance premise, retain the actual returned based homotopy, and weaken its entire-image avoidance in the same direction. Do not omit the bottom or top loop clause. The conjunction projections in the actual definition are `.1`, `.2.1`, `.2.2.1`, `.2.2.2.1`, `.2.2.2.2`.

Rewrite E'(n) by its defining equality and apply the existing exact component equality and noncompactness theorems. No noncompact ambient-space assumption is needed for this generic result: compact ambient spaces may have empty surviving tails.

## Environment and actual-original handoff

Use the pinned official435 Lean binary from the existing environment. Prepend only DS114's own object directory, retain root's `filled_compact_hull/objects`, and preserve the complete existing `filled_compact_hull/environment.json` LEAN_PATH in its order. Append any still-missing directories from `actual_working_level_sc_contract/environment.json`, preserving their order. In particular retain the existing DS113 object directory and the existing directory resolving `ControlledExhaustion.olean`. Import the compiled dependencies; do not rebuild root hull, DS113, Mathlib, or other unchanged dependencies. Root supplies exact approved dependency host pins. No Engine/global-environment edits.

Keep OriginalRealization R unchanged. E' is a separate improved compact exhaustion; generally it is NOT the original g-sublevels, so it cannot replace `R.exhaustion` while preserving `R.exhaustion_eq`. The actual-R wrapper uses the SAME bottom/top maps, whole deformations, and `R.control`, then retains the newly proved control on E'.

The frozen [endpoint proof](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_working_level_sc_contract/OriginalTailComponentEnds.lean) is specialized to original R-stages. Applying its component-range argument to E' requires the corresponding same-R arbitrary-compact-stage specialization using the NEW retained control; do not silently change R. Root owns that handoff. [Probe005 source](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_working_level_sc_contract/probes/ProbeLocalTopology.lean) verifies local connectedness via `ChartedSpace.locallyConnectedSpace Euclidean4 P`, the explicit convex unit-interval local-path-connected instance, and `(CappedBoundary.cappedOpen U).isOpen.locallyConnectedSpace`; local compactness uses the analogous explicit open-subspace proof. Connectedness uses `R.contractible`. No Boundaryless is used.

Deliver the actual theorem, official435 compile and first all-owned standard-three-axiom safety audit in DS114's assigned scope. This proves compact-component cleanup with all original controls. It does not prove a smooth new frontier, closed-tail collar correspondence, component injectivity, handle exchanges, middle-level SC, or a product theorem.
