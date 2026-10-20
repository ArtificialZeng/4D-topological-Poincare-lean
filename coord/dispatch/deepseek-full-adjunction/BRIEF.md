# DS080 — actual full original Morse adjunction upper transport and end traces

Owner DeepSeek, existing isolated `/Users/zeng/Lean4D-worktrees/deepseek-4`, branch agent/deepseek-4, exclusive NEW `research/git_deepseek/DS-080-original-all-cell-adjunction/`. DS079’s difficult new Sigma/continuity前置已由Codex接管，复杂类型不要重查。本任务复用既有全原AllStrataAdjunction，不创建新的cells/face/Sigma/compactness模型。

Exact producer: Codex `f1f93b5474998d1478bea647724b62e8dd160e76`, four actual4.35 sources/all29-owned standard3. Import `ActualAllCellUpperTransport` and `AllStrataAdjunction`. Add `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_all_strata_pair_pasting/objects` plus its environment.json unchanged dependency bank. Namespace `Poincare4D.ActualAllStrataPairPasting`.

The entire already available original source is `A.cut.adjunction`. Its existing proof `A.cut.unionHomeomorph (hg.continuous)` maps to `(A.cut.lowerSet ∪ range A.cut.allCellMap : Set originalW)` exactly, which is `allAttachmentSource A`. Existing `allStrataPastingHomeomorph A` maps that set to `{w|normalizedFamily A(w,0)≤0}`. No cell/range/compactness rebuild is needed. Please WRITE the new Lean source immediately before optional API browsing. At most read these two exact source files and the existing original AllStrataAdjunction template; no recursive grep over repositories or searches for nativeModel/CompactSpace Sigma.

Use the EXACT original header from ActualAllCellUpperTransport. `nativeModel` is just the already elaborated model `((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))`; write that literal expression if convenient. No source search for that alias is required. Keep the original real W with boundary; do not require it Boundaryless.

## CP1 — formal original adjunction, normalized target, actual point formulas

With the same F/A and only T2P + `hg : Continuous g`, construct

```lean
originalAdjunctionInitialHomeomorph (A) (hg) :
  A.cut.adjunction ≃ₜ ActualAllStrataPairPasting.allAttachmentTarget A
```

by composing the TWO already proved homeomorphisms just named. For x:A.cut.lowerSet and q:A.cut.cells, prove the literal value equals the pasted map of the underlying original lower point / entire original cell respectively; consume `A.cut.unionHomeomorph_lower` / `_cell`. Do not assert all lower points fixed.

## CP2 — eliminate A/flow parameters from final original upper comparison

Use `exists_actual_all_cell_upper_transport` (exact original F,hends,c∈allCriticalValuesF,eta>0,smooth/properg,originalbottom/topbaseline identities, original smoothP/T2) to internally select rho,A,E,e0. Compose `A.cut.unionHomeomorph hg.continuous` with e0:

```lean
∃ rho, 0<rho ∧ rho≤eta ∧ ∃ A : JointRoundings F c rho,
  Nonempty (A.cut.adjunction ≃ₜ ({w : originalW | g w≤c+A.b/4} : Set _))
```

Preserve the actual forward value formula `E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z))` and original lower/cell copy formulas. No arbitrary new homeomorphism/input certificate, no removal of interior points. This uses ALL original interior/bottom/top cells and the literal whole original g upper sublevel.

## CP3 — actual two-end trace, if current dependency is compiled

The actual all-cell map preserving both ends is already author compiled separately, import `AllStrataBoundaryPreservation` from C/research/git_codex/all_strata_pair_boundary_preservation/objects. Exact namespace `Poincare4D.AllStrataPairBoundaryPreservation`, `allStrataPastingHomeomorph_ends_iff A x` / `_symm_ends_iff A y` are conjunctions of original bottom/top membership iff. Do not reprove these or the flow.

For each original end Q = range(bottomU) and range(topU), prove the resulting composed upper map sends z into Q iff

`(∃ x : A.cut.lowerSet, x.val∈Q ∧ z=A.cut.lowerCopy x) ∨ (∃ q : A.cut.cells, A.cut.allCellMap q∈Q ∧ z=A.cut.cellCopy q)`.

Use existing exact `A.cut.unionHomeomorph_trace` and actual pasted-map+ambientE end iff. No `trace` assumption. These traces must preserve the cell contribution. If dependency unavailable, freeze CP1–CP2 now and record exact CP3 dependency, do not invent a hypothesis or stop after API mapping.

## Execution and final handoff

No active author writes this scope. Do not touch DS079 (Codex owns its precondition rescue), old Desktop, other source files, accounts/permissions/models/safety, no new worker or public push. Existing workspace-write/40steps/1200seconds budgets remain. First create compilable math source, then actual official4.35 compile and #print axioms; fix local failures. Write exact READY_FOR_COMMIT.json inside own scope after real successful source build (manifest format in CLI prompt); host commits after worker exit. Preserve failures and source hashes. Continue CP1→CP2→CP3 without ordinary review/Start prompts. Original Freedman theorem, iterated slabs, handle cancellation and DET are NOT claimed complete.
