# Finite disjoint closed-region pair pasting — CP2

Owner: Codex proof-engineering subagent, `agent/codex` (not external Claude).
Exclusive scope: `research/git_codex/finite_closed_region_pair_pasting/`.

Proof and actual verification commit: `205a32e277b145888f13b68b4fb937a3593284b9`.

## Exact finite construction

`Poincare4D.FiniteClosedRegionPairPasting.finiteClosedRegionPairHomeomorph`
constructs `S ≃ₜ T` for arbitrary ambient `[TopologicalSpace X]` and `[Fintype ι]`,
from EXACTLY these original data:

```lean
K : ι → Set X
hK : ∀ i, IsClosed (K i)
hd : Pairwise (fun i j => Disjoint (K i) (K j))
h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X)
houtside : ∀ x, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T)
hfix : ∀ i (x : (S ∩ K i : Set X)),
  x.val ∉ interior (K i) → (h i x).val = x.val
```

No Hausdorff/T2 axiom, S/T closedness, global ambient homeomorphism, nonempty
index type, or extra preservation condition is assumed. The outside hypothesis
is ONLY on the complement of ALL interiors. It is NOT strengthened to agreement
outside each individual interior; other regions may genuinely change S there.

## Actual pointwise consumer formulas

- `finiteClosedRegionPairHomeomorph_on_region`: at every x in any original K i,
  the resulting ambient value is exactly the given `h i` applied to x.
- `finiteClosedRegionPairHomeomorph_outside_interiors`: at every x outside
  `⋃ i, interior (K i)`, the resulting ambient value equals the original x.

The function genuinely selects the unique containing closed region when there
is one, and uses the literal identity outside all closed regions. Disjointness
proves that this agrees with EVERY requested local map. Both inverse identities
are proved. The inverse seam equalities are derived from the original hfix,
houtside and pairwise disjointness, not accepted as another certificate.

## Existing API reuse

This extends single-region CP1 `eab291281b14b6934b76393c784fd797bf64bf1a`.
The pinned Mathlib already supplies `LocallyFinite.continuousOn_iUnion` and
`locallyFinite_of_finite`. The actual finite-cover continuity proof uses those
APIs directly, plus finite closed union and `ContinuousOn.union_of_isClosed`.
The original S is covered by the closed preimages of ALL K i together with the
closed complement of their union of interiors. The map is continuous on each
piece by the ORIGINAL local homeomorphism or the actual seam identity.

No new infinite-family theorem or general gluing framework is introduced.
Internal pointwise algebra has no need for finiteness, but the constructed
homeomorphism explicitly requires the intended finite index type.

## Nonvacuity and actual verification

`Sanity.lean` proves that for EVERY finite disjoint closed family and EVERY S,
the identity local pair family is a genuine input witness and the constructed
map equals `Homeomorph.refl S`. It handles empty indices, empty regions and
multiple regions without silently adding Nonempty or a dimension inequality.
The mathematical source and this sanity proof are actually compiled with the
pinned official Lean4.35, zero warnings. `FiniteClosedRegionPairPasting-006`
returned exit0 in 3.58s; `Sanity-001` and `Audit-001` also returned exit0.
The owned audit checks all TWENTY-FIVE private/generated and public constants, prints the exact main types, and rejects any
nonstandard axiom, unsafe/partial/implementedBy or owned axiom. Exact final
receipts/source hashes are in VERIFICATION.json and build/. Failed author
attempts are distinct and are not counted as accepted proofs.

## Actual consumer and scope boundary

Consumer: local sublevel comparisons in multiple pairwise-disjoint ORIGINAL
Morse native R₂ closed regions of the SAME actual W. Root supplies the actual
region pairs and global outside agreement; DS078 supplies native frontier/seam
facts. This module proves the finite pasting once those actual inputs are
supplied. It does not itself instantiate that geometric producer, construct a
moving-level boundary-preserving flow, prove a product, cancel handles or
complete DET/smoothing/the original Poincare theorem. No architecture or module
completion estimates were altered.
