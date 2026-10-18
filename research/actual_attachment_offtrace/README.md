# Actual ordinary-attachment branches away from the trace

Two research sources are frozen, compiled with official Lean 4.35.0, and audited:

| Source | Public declarations | SHA256 |
|---|---:|---|
| `AdjunctionOffTrace.lean` | 20 | `4c4344b7ca5c4849e7feda222b758d4046f4d08358e759f9c9c805ca3dfb8fba` |
| `ActualAttachmentOffTrace.lean` | 14 | `b75f7cc7b589252c3976194c19d95ee33866308d493754436c4c8103c86e1603` |

Both complete source checks produce `.olean` files and return exit 0, no diagnostics or warnings. All **34 public declarations** have standard-three-only axiom queries (`propext`, `Classical.choice`, `Quot.sound`). Nine source/dependency hashes are unchanged. Evidence is in `verification.json`, the two source logs, `axioms.log`, `AxiomAudit.lean`, and before/after hashes. `run_verification.py` reproduces the gate, placing this research directory before the resolved project `LEAN_PATH` and invoking the explicit official compiler.

No original reference source, frozen main167 source, or RC3 source is changed. Existing reference `Attachment.Basic` and `Manifold.Attachment.AdjunctionInjectivity` supply the actual quotient map, canonical inclusions, their injectivity and exact cross-branch equality criterion. A search of the existing attachment APIs found no ready off-trace open-embedding endpoint; the new proof reuses these exact pieces.

## Generic actual ordinary adjunction

Namespace `Poincare4D.AdjunctionOffTrace`.

For arbitrary maps `i : A → B`, `f : A → X`, define:

```lean
CellAway i   := (Set.range i)ᶜ
ParentAway f := (Set.range f)ᶜ
cellAwayMap i f   := adjunctionCell i f ∘ Subtype.val
parentAwayMap i f := adjunctionLower f ∘ Subtype.val
```

The complements above are actual subspaces of the two original pieces. For **every** subset `S` of the relevant away-domain, including nonopen subsets:

```lean
preimage_image_cellAwayMap i f hf S :
  adjunctionMk i f ⁻¹' (cellAwayMap i f '' S) =
    Sum.inl '' (Subtype.val '' S)

preimage_image_parentAwayMap i f hi S :
  adjunctionMk i f ⁻¹' (parentAwayMap i f '' S) =
    Sum.inr '' (Subtype.val '' S)
```

The proofs analyze both summands. Same-branch equality is handled by the actual proved branch injectivity; opposite-branch equality would exhibit an attaching parameter and contradict membership in the away-domain. These are complete preimage equalities, not only an analysis of selected representatives.

Consequently:

- `isOpenEmbedding_cellAwayMap i f hf hiClosed` needs only `Injective f` and `IsClosed (range i)`.
- `isOpenEmbedding_parentAwayMap i f hi hfClosed` needs only `Injective i` and `IsClosed (range f)`.

For an open `S`, its subtype image is open in its original piece because the attaching range is closed. The relevant sum inclusion has open image. The **actual** coinduced quotient topology therefore makes the quotient image open. Together with the existing continuity and injectivity this proves a genuine open embedding. No topology on `A`, continuity of the attaching maps, compactness, Hausdorffness, or supplied chart conclusion is needed for these generic endpoints.

`trace i f := range (adjunctionCell i f ∘ i)` is the actual attaching image; `trace_eq_parent_trace` proves equality with the parent-side expression. `point_cases i f q` proves, for every actual quotient point:

```lean
q ∈ range (cellAwayMap i f) ∨
q ∈ range (parentAwayMap i f) ∨
q ∈ trace i f
```

This exhaustion requires neither injectivity nor closedness. It follows by actual quotient induction and deciding whether the representative lies in the attaching range. `cover` gives the corresponding union equality with `univ`.

## Actual marked plumbing attachment

Namespace `Poincare4D.ActualAttachmentOffTrace`.

- `ChildAway c` is the complement of the actual `outerMark c` range in the actual child plumbing space.
- `ParentAway p` is the complement of the actual `ActualPlumbingAttachment.attachingMap p` range in the actual parent plumbing space.
- `childAwayMap p c` / `parentAwayMap p c` are exactly the existing actual `childInclusion` / `parentInclusion` after the subtype inclusion; the two `_apply` theorems are `rfl`.
- `isOpenEmbedding_childAwayMap p c` / `isOpenEmbedding_parentAwayMap p c` instantiate the generic theorem using **already proved** closed embeddings of the two actual marking maps. They add no hypothesis or constructor field to the original objects.
- The two `preimage_image_*` theorems retain the full arbitrary-subset quotient equations for the actual `Next p c`.
- `attachingTrace p c` is exactly `range (childInclusion p c ∘ outerMark c)`; `attachingTrace_eq_parent_trace` identifies the actual parent expression.
- `point_cases p c q` returns the three alternatives in order: child away, parent away, attaching trace. `cover p c` proves `(range childAwayMap ∪ range parentAwayMap) ∪ attachingTrace = univ`.

These results supply the actual off-trace open branches and exhaustive classification needed for a later atlas assembly. They do not assert an edge or interior-trace local comparison, a complete atlas on `Next`, framing, an infinite tower, or the final Poincaré theorem.
