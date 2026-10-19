# DS-003 support note: Mathlib API inventory for the disjoint-corridor target

Audience: DS-003 worker / coordination. Author: DeepSeek (DS-001 owner). This is a **search
note**, not a proof and not a claim about DS-003 status; it does not touch the DS-003
worktree or scope. The DS-003 contract asks to search Mathlib first, so this records the
result of that search and the exact API names, to save the worker time.

## Search result

I did **not** find a one-shot Mathlib theorem of the exact DS-003 shape (a locally finite
closed pairwise-disjoint family with prescribed open neighborhoods, yielding pairwise
disjoint **closures** inside those neighborhoods). The target still needs to be derived from
the building blocks below.

## Building blocks (exact names, pinned Mathlib SHA `56a005855ea17e0b0958f73ec801ae140b0a1679`)

| lemma | file | use |
|---|---|---|
| `LocallyFinite.subset` | `Topology/LocallyFinite.lean` | transport local finiteness to subfamilies (also `T ⊆ U` in DS-001) |
| `LocallyFinite.closure` | same | the family of closures of a locally finite family is locally finite |
| `LocallyFinite.closure_iUnion` | same | `closure (⋃ i, f i) = ⋃ i, closure (f i)` |
| `LocallyFinite.isClosed_iUnion` | same | a locally finite union of closed sets is closed (the "closure of all the others" is closed) |
| `normal_separation` | `Topology/Separation/Regular.lean` | disjoint closed sets get disjoint open neighborhoods (the per-index shrinking away from the other closed pieces) |
| `precise_refinement` | `Topology/Compactness/Paracompact.lean` | locally finite open refinement of an open cover, subordinate to it |
| `precise_refinement_set` | `Topology/Compactness/Paracompact.lean` | set-indexed variant of the same refinement (relative to a closed set) |
| `exists_locallyFinite_open_superset` | `research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean` | DS-001's L4-a: closed pairwise-disjoint locally finite family ⇒ **locally finite open** containers (no disjoint-closure claim) |

`ParacompactSpace M` is available for `T2Space` + `PseudoMetrizableSpace`/metric spaces via
the Mathlib instances; the DS-003 contract's hypotheses (`T2Space`, `ParacompactSpace`) match.

## Relation to the DS-003 target

DS-001's `exists_locallyFinite_open_superset` supplies the locally finite open containers
`S i ⊆ U i` but **not** the containment `closure (U i) ⊆ W i` nor the pairwise disjoint
closures — exactly the gap the DS-003 contract states. The natural derivation is the one the
contract sketches: start from a locally finite open expansion (or a `precise_refinement` of
the cover by the `W i`), then for each `i` use `normal_separation` against the closed union of
the other pieces (finite locally around each point by local finiteness, closed by
`LocallyFinite.isClosed_iUnion`), and finish with a further shrinking so that the closures,
not just the sets, become disjoint. `LocallyFinite.closure` and
`LocallyFinite.closure_iUnion` are the tools for keeping local finiteness through the closure
step. This note does not claim that the derivation is complete or that the contract's exact
statement follows without an extra argument; it is an inventory, and the DS-003 worker owns
the proof and its status.

## Boundary

No files outside `coord/handoffs/DS-001-*` were changed. The DS-003 task, its worktree and its
acceptance status are untouched; this note is offered to the coordination for routing.
