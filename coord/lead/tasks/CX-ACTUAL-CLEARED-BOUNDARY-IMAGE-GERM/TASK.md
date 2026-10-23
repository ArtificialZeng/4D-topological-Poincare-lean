# CX-ACTUAL-CLEARED-BOUNDARY-IMAGE-GERM

Owner: Codex internal actual_native_start_data. READY for explicit dispatch; exclusive new scope /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cleared_boundary_image_germ/. No edits to other mathematical scopes. No push.

## Real consumer and mathematical reason

The compiled actual original clearing produces BoundaryAgreement for the original compact sphere and new proper regular map. FiniteWhitneyCancellation.BoundaryData.stationary needs the ORIGINAL sheet's range equation on a whole boundary collar, not only pointwise source germs. The following elementary compactness theorem is the next exact input: it supplies an ambient open neighborhood of the entire original boundary on which the two ranges agree. It does not assert a uniform collar or BoundaryData yet.

## Frozen targets to implement before Core

Generic (N and M arbitrary universes; compact source N, Hausdorff ambient M):

```lean
∀ (N M : Type*) [TopologicalSpace N] [CompactSpace N]
  [TopologicalSpace M] [T2Space M] (f g : C(N,M)) (C : Set M),
  (∀ x y, y ∈ C → (g x = y ↔ f x = y)) →
  (∀ x, f x ∈ C → g =ᶠ[𝓝 x] f) →
  ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧
    (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
    (∀ y ∈ V, (y ∈ Set.range g ↔ y ∈ Set.range f))
```

Then actual boundary specialization (same hypotheses on N/M, ι Fintype, δ : ι→ℂ→M):

```lean
BoundaryAgreement f g δ →
 ∃ V : Set M, IsOpen V ∧ boundaries δ ⊆ V ∧
  (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
    (∀ y ∈ V, (y ∈ Set.range g ↔ y ∈ Set.range f))
```

Finally derive the literal original nativeClearingConclusion strengthened by this open range-agreement neighborhood using its BoundaryAgreement field and compact source, with no additional successful image-neighborhood input. Freeze exact conclusion separately; retain SAME g/δ/f, do not change original clearing target. No canonical ambient SC/boundaryless assumption.

## Proof hint, not a new assumption

Set U := interior {x | g x = f x}; source germs put all original boundary fibers inside U, and exact fibers do the same for g. Keep the stronger whole-source fiber equivalence on V as well as range equality. Since Uᶜ is compact, V := (f '' Uᶜ ∪ g '' Uᶜ)ᶜ is open. C is inside V and any preimage of a point of V lies in U, so f=g there. This gives a whole ambient open neighborhood even when C is not compact. Do not assume g injective or either f/g is ambient homeomorphism.

## Dependencies

Original clearing scope already Main002/Raw001/ALL13 compiled; proof SHA will be supplied when sealed. Existing BoundaryAgreement definition: mirror research/manifold_arc_realization/ManifoldFiniteFamilyDiskClearing.lean:31. Pushforward2984c6cc6, actual finite working region6e0b9a397, Position transport57c43c8a. Import current OriginalSingleClearingMain only for the concrete specialization; generic result should retain minimal mathematical assumptions.

## Validation and handoff

Reuse the bounded official Lean4.35 builder/environment from actual_original_single_disk_clearing by changing only own-scope paths and placing own objects first. Freeze Target with successful receipt before Core. Actual Main/raw consumer and all-owned std3/safety incl generated/private declarations, source-bound receipts. No sorry/admit/new axioms/unsafe/partial/implementedBy. Preserve failed attempts. Source/proof metadata allowed; request CD index before committing. Explicitly distinguish source-germ→ambient-image-germ from actual collar producer/embeddedness/DET.
