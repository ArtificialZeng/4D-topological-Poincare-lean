# DS-078 HANDOFF — bottom author-compiled; top blocked on the P-vs-U chart inclusion API

## Compiled and committed (author build)

`NativeRegionFrontier.lean` now contains the repaired bottom proof (my `85543b0a4` body, root's
type/API repair per GUIDANCE-03) and author-compiles with official Lean 4.35:

```
python3 …/DS-078-native-region-frontier/compile.py NativeRegionFrontier
→ NativeRegionFrontier EXIT 0
→ build/NativeRegionFrontier-001.json: exit_code 0, source_sha256 = f6f4783320bbafd9… (pre-axiom-print)
```
`#print axioms nativeBottomPoint_mem_interior_range` → `[propext, Classical.choice, Quot.sound]`.

Delivered lemmas: `continuous_morseNorm4`, `openBottomNeighborhood`, `isOpen_openBottomNeighborhood`,
`nativeBottomPoint_mem_openBottomNeighborhood`, `openBottomNeighborhood_subset_range`, and the terminal
`nativeBottomPoint_mem_interior_range`.  The mathematical proof is DeepSeek's; the repair (open-preimage
API, inverse-chart substitution, one subtype-ext layer, Iio/intersection unfolding) is root's.

## Top interior: exact typed obstruction (subtask stopped, not the whole task)

`nativeTopPoint A p z : CappedCylinder (U : Set P)` is
`⟨((F.top.D p.val).χ z.val.1).val, ⟨1 - z.val.2, …⟩, Or.inr (χ z.val.1).property⟩`, i.e. the ambient base
is `((χ) y).val : P` while the top chart is
`(F.top.D p.val).χ : OpenPartialHomeomorph (MorseModel 4) U` — **target ⊆ U, not P**.  The bottom recipe
needs a chart whose target is a subset of `P`, so the clean route is the composite

`χP : OpenPartialHomeomorph (MorseModel 4) P := (F.top.D p.val).χ.trans (U ↪ P as an open partial homeomorph)`

The inclusion-as-`OpenPartialHomeomorph` API was **not found** under the names tried in this environment:
`IsOpen.openPartialHomeomorph`, `OpenPartialHomeomorph.ofIsOpen`, `TopologicalSpace.Opens.openPartialHomeomorph`
(all `unknown constant`).  Without it the top neighbourhood must be written with an `∃ hu : w.val.1 ∈ U`
(an existential over the top-branch U-membership proof) because `⟨w.val.1, hu⟩ : U` depends on `hu`, which
makes the openness proof and the range-equality proof materially different from the bottom case.

**Ask for root**: either the exact name of the open-subtype inclusion as an `OpenPartialHomeomorph U P`
(or a `χ → χP` composition lemma) in this object bank, or approval of the `∃ hu` formulation of
`openTopNeighborhood` (with `w`'s own top-branch proof supplied by the cylinder's second component).

## Frontier equalities (ready once CP1 top lands)

For `z : endRegion 4 R` with `nativeBottomPoint A p z ∈ frontier (range …)`:
`z.property.2 : morseNorm 4 z.val.1^2 + 2*z.val.2 ≤ R^2`; if strict, the bottom CP1 gives interior, which
contradicts the frontier (frontier excludes interior: `frontier s ⊆ sᶜ ∪ ∂…`, use
`mem_frontier_iff` / `not_mem_interior`), hence `≤` upgrades to `=`.  Top is the same with the top CP1.

## Status

Bottom CP1 compiled and committed; top CP1 and both frontier equalities remain open; the original theorem
is not claimed.  Drafts, failed logs (`build-attempt1.log`), and earlier commits are preserved.
