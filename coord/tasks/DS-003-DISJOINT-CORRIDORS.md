# DS-003-DISJOINT-CORRIDORS

Owner: additional DeepSeek CLI worker 3.
Branch/worktree: `agent/deepseek-3`, `/Users/zeng/Lean4D-worktrees/deepseek-3`.
State: READY; proof/peer/integration SHA: null.
Writable source scope: `research/git_deepseek/DS-003-disjoint-corridors/`.
Handoffs/evidence: `coord/handoffs/DS-003-*`, `coord/milestones/DS-003-DISJOINT-CORRIDORS/`.
Source/consumer: normal-space shrinking of locally finite closed families,
needed for the disjoint normal-tube corridors in Lashof p.308 step 7.

## Exact mathematical target

Prove the following with the original sets and ALL indices retained. First
search Mathlib/reference APIs to avoid reproducing an existing theorem.

```lean
theorem exists_locallyFinite_disjoint_open_thickenings
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    (S W : ι → Set M)
    (hS : ∀ i, IsClosed (S i)) (hLF : LocallyFinite S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hW : ∀ i, IsOpen (W i)) (hSW : ∀ i, S i ⊆ W i) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U
```

Check exact syntax against pinned Mathlib, not a speculative substitute.
The topology assumptions should suffice by normality and locally finite
shrinking. Do not add the desired disjoint neighborhoods as a hypothesis.

DS-001's `exists_locallyFinite_open_superset` gives locally finite open
containers, NOT pairwise disjoint closures. Reuse it if appropriate, with
an immutable copied source/import and honest predecessor status; otherwise
derive the needed refinement directly from Mathlib. One possible proof is
subordinate LF open expansion, normal shrinking avoiding other closed sets,
deleting other closures, then a further shrinking to obtain disjoint
CLOSURES. Check all local-finiteness/closed-union hypotheses explicitly.

The result supplies disjoint corridors around ALREADY disjoint closed ray
images, subordinate to prescribed neighborhoods (and hence to protected-set
complements when disjoint). It does not make rays embedded or flat and does
not produce the global product tube charts. Preserve that boundary.
Provide a genuine infinite-family example or a direct consumer instantiated
at closed proper-ray images; do not present an empty family as the only test.

## Delivery

Create TARGET.md, Lean source, an accurate short REPORT, and actual official
Lean4.35.0 compilation/all-owned standard-three-axiom safety audit using
tools/lean_check.py. Old caches and other worktrees are read-only. No
sorry/admit/custom axioms, unsafe/partial or desired-output certificates.
Only the scopes above may change. No dependency/toolchain/shared-file edits,
public push or Git index/history changes; root will commit the scoped
DeepSeek-authored result and record the exact SHA separately. Stop on quota,
authentication or permissions failure; do not switch model/account/API route.
