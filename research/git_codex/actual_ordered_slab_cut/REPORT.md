# Actual ordered slab cut — author checkpoint

Contributor: **Codex**, not external Claude.

## Proven scope

`exists_original_ordered_slab_smooth_cut` starts with the literal original capped cylinder, `OriginalMorseData U g f₀ f₁`, native critical-value injectivity in `(a,b)`, `a < b`, and noncriticality of **both original physical boundary functions on the entire closed window `[a,b]`**. The theorem internally calls the already-proved actual relative finite index-ordering producer and returns a genuinely new smooth proper function `g′` with a complete `OriginalMorseData U g′ f₀ f₁`.

The change is supported on a compact set in the original open slab and the native interior. Every original native critical point and its Morse index is preserved. The function agrees with the original outside that compact set. The protected neighborhood is retained; the complete old physical product neighborhoods are restricted by removing that support. Both original end functions remain literally `f₀` and `f₁`.

The cutoff is constructed from the finite set of actual native critical values: insert `a` into the low-index values and `b` into the high-index values, prove every low value is less than every high value using actual index sorting, and take the midpoint of the maximum low value and minimum high value. The inserted anchors handle either empty critical side. The result is a genuine `t ∈ (a,b)` with every band critical point of index at most two strictly below and every band critical point of index at least three strictly above it.

The native interior and both physical boundary restrictions are actually regular at `t`. The literal subtype `FullLevel U g′ t` receives the existing canonical smooth four-dimensional halfspace atlas, an actual `IsManifold (𝓡∂ 4) ∞` instance, a smooth inclusion into the original five-dimensional native model, compactness from genuine properness, and the exact physical-boundary classification. There is no whole-cylinder boundaryless assumption.

## Real nonemptiness, not an empty-level inference

The final producer also gives a conditional resident construction from original low-index and high-index critical points in the original slab and a real `Joined` path between those same original cylinder points. Critical/index and band preservation prove that the new values really bracket the new cut, and the intermediate value theorem on the actual path supplies a point of the new literal level. Without these resident/path inputs, the theorem deliberately does not assert nonemptiness.

## Boundaries of this result

This is one **boundary-regular compact slab**. It does not sort across physical boundary critical values. Index zero/one points may remain below the cut, and index four/five points may remain above it. It does not assert that every original handle sphere can be transported to the cut through a regular interval: other critical points can lie in between. It does not establish the level fundamental group, dual spheres, Whitney disks/moves, DET, handle cancellation, a product structure, or the original Poincare theorem.

## Dependencies and reproducibility

The actual index-ordering dependency is proof `1b32baed78d9b44770de916c34c7a327eba13984`. The full atlas and physical-boundary proofs are existing frozen original-level constructions, consumed directly without changing their definitions. New mathematical modules are exactly `FiniteIndexCut`, `OriginalOrderedSlabCut`, `OrderedCutResident`, and `OrderedCutLevelAtlas`. `environment.json`, `compile.py`, successful per-source receipts and the owned-declaration audit record the official Lean 4.35.0 build and precise compiled bytes.
