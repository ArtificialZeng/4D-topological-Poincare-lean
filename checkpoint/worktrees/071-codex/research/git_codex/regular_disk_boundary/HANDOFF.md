# Actual regular boundary homotopy producer

Status: three new full sources compiled under official Lean 4.35.0. This closes the permitted geometric sub-obligation; **literal boundary `I.rlp` is not claimed**.

## Available result

Import `RegularDiskBoundaryCompression`, namespace `LashofRegularDiskBoundary`. For `E` a proper real normed vector space and arbitrary topological `Q`, `exists_boundary_homotopy_filler` takes:

- all original faces `f : Fin (m+2) → Germ (Face m) E Q (closedBall 0 1)`;
- ordinary double-face equality, with no supplied whole-boundary representative;
- the original bottom `g : Germ (Simplex m) E Q {0}` and its original face restriction equalities.

It actually constructs `G` on the full simplex over the original closed disk and `H` on the whole coordinate boundary times `I`, with:

1. `restrict {0} G = g`;
2. every face of `H` at time zero equals the corresponding original `f j`;
3. `H` at time one equals the boundary restriction of `G`;
4. the entire `restrict {0} H` is the time-constant pullback of the original `g` on the boundary.

`exists_disk_extension` also constructs the empty-boundary/zero-simplex extension, in fact for any topological parameter space and without `ProperSpace E`.

The actual boundary has all `m+2` faces of the `(m+1)`-simplex. In particular `m=0` is the two-endpoint boundary, with the correctly empty double-face parameter; zero-simplex extension is treated separately. The spatial disk is nonempty since it contains the original zero.

## What was constructed

`RegularBoundaryPasting` defines the literal coordinate boundary, its face homeomorphisms and finite closed cover, then invokes the existing `LashofFiniteParameterPasting.exists_paste_finite`. Total regularity is preserved by that established theorem.

`RegularBoundaryGermRepresentatives` intersects the finitely many actual spatial domains and double-face equality witnesses, pastes the boundary family, and proves equality on the whole boundary from its original faces. Its terminal `exists_boundary_comparison_representatives` returns the boundary family, a representative of the original bottom simplex, and actual `AgreeNear X` between them. This layer works for arbitrary topological `M,Q` and arbitrary `X ⊆ K`; it assumes neither compact parameters nor closed `X`.

`RegularDiskBoundaryCompression` directly consumes the two existing terminals in `DiskPointCompression.lean`, preserving the same original boundary and bottom data. The existing source is read-only; its credit is unchanged. No homotopy-group comparison, fibration, desired filler or inverse is an input to these new results.

## Exact records

- `RegularBoundaryPasting.lean`: 139 lines, SHA `ae3efd1637abfa64e0b55ccf165986f0aefaa8418be131b4eb13fd765190f479`; `build-boundary/run-001.json` exit 0, zero diagnostics; three printed declarations standard-three only. This file was produced by the disjoint `core_semantics` child.
- `RegularBoundaryGermRepresentatives.lean`: 133 lines, SHA `c41a229e1057d1805f0ac3dde259ca1aa4f97fe2a6c2f754d2b7059c4c84969c`; `build/RegularBoundaryGermRepresentatives-001.json` exit 0, zero diagnostics; three printed declarations standard-three only.
- `RegularDiskBoundaryCompression.lean`: 94 lines, SHA `f9ed10c6dd0939b5b7375e8a0a9753984149f8674575e8618ed3eea265bc793f`; `build/RegularDiskBoundaryCompression-003.json` exit 0, zero diagnostics; both terminals standard-three only.

Compression run 001 already proved both terminals, with one unused-section-variable warning. Run 002 preserved a failed comment/`omit` placement during removal of that warning; run 003 fixes only the placement and is the final success. Every numbered build retains its exact source snapshot. `SOURCE_RECORD.json` binds the final sources to successful receipts. `environment.json` records the complete usable path, beginning with this scope's `objects/` and `build-boundary/objects/`, then the existing DiskPointCompression object and inherited read-only banks. No old library was rebuilt, no all-library audit was run, and no Git mutation was performed.

## Remaining exact gap

The produced boundary is homotopic to the extension boundary, relative to the original point germ; it is not yet literally that boundary. A relative homotopy-extension lift would make it exact, but the necessary regular disk→point restriction fibration has not been found in the bounded relevant API check. See `FIBRATION_GAP.md`; this is a concrete formalization obligation, not a claim of an open mathematical problem.
