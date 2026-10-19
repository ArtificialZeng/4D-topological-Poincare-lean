# DS-044 COMPLETE — CONDITIONAL_PROTECTED_CONSUMER_PROVED

**Status**: `CONDITIONAL_PROTECTED_CONSUMER_PROVED`.
**Scope**: `research/git_deepseek/DS-044-protected-null-quotient/ProtectedNullQuotient.lean`,
namespace `DS044ProtectedNullQuotient`, with the packet's `environment.json` / `compile.py` and its
receipts/objects.  No Claude/Codex file edited; no new quotient, metric, setoid, large-fibre or
flatness proof; the superseded general fibre brief was not executed.

## Actual compiler result

```
python3 …/DS-044-protected-null-quotient/compile.py …/ProtectedNullQuotient.lean ProtectedNullQuotient
→ exit_code 0, 2.48 s, source SHA256 d8919b78997cde46… 
```

## The five contract terminals (hq and hB explicit in every type)

With `E : ι → Set X`, `q : X → Q`, `B : Set X`, `hq : ∀ x y, q x = q y ↔ nullRel E x y`,
`hB : ∀ i, Disjoint (E i) B` universally quantified via `include hq hB`:

```lean
theorem fiber_singleton_of_mem_protected {x : X} (hx : x ∈ B) : q ⁻¹' {q x} = {x}
theorem preimage_image_protected : q ⁻¹' (q '' B) = B
theorem injOn_protected : Set.InjOn q B
theorem nontrivial_fiber_disjoint_protected (y : Q) (hy : (q ⁻¹' {y}).Nontrivial) :
    Disjoint (q ⁻¹' {y}) B
theorem exists_protected_homeomorph [TopologicalSpace Q] [T2Space Q]
    (hqc : Continuous q) (hBc : IsCompact B) :
    ∃ h : B ≃ₜ (q '' B), ∀ b : B, (h b).val = q b.val
```

## Axiom audit (`#print axioms`, same run)

All five: `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no sorry/admit, no custom axioms.

## Proof method

* The relation law `q x = q y ↔ nullRel E x y` and `hB` force every protected point to be alone in its
  fibre: the only alternative `∃ i, x ∈ E i ∧ y ∈ E i` is impossible because members of `E` miss `B`.
* Saturation, injectivity on `B`, and the disjointness of nontrivial fibres from `B` follow directly;
  `B = ∅` is handled by the same proofs (no nonemptiness assumed, and the task is not specialised to it).
* The homeomorphism is the **original** `q`: the map `b ↦ ⟨q ↑b, ⟨↑b, b.property, rfl⟩⟩` is continuous
  (`Continuous.subtype_mk` of `hqc ∘ Subtype.val`), bijective (injectivity from `injOn_protected`,
  surjectivity by exhibiting the preimage in `B`), and `Continuous.homeoOfEquivCompactToT2` upgrades it
  using `isCompact_iff_compactSpace.mp hBc` and `T2Space Q`.  The displayed pointwise equality
  `(h b).val = q b.val` holds definitionally.

## Boundary

Conditional preservation only: this does not choose `B`, does not prove the actual attaching region
meets the contract, and proves no relative Theorem 8.1, smoothing, Casson standardness or Poincaré
statement.  The downstream instantiation `B = α₁ '' A` still requires the author's geometric
protected-boundary disjointness.  Compiles used: 2 targeted repairs (of twelve); window
08:09:15Z → 08:09:33Z.
