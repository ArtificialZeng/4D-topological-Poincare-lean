# Actual finite-kink boundary product tubes

All seven Lean sources are frozen. They use canonical official Lean 4.35 sources and do not edit the canonical project or prior research. `source-freeze.json` records exact source SHA-256 values. Reproduce the full author gate from the project root with:

```sh
python3 research/finite_kink_generator_tubes/verify.py
```

The gate compiles every entire source into fresh `evidence/objects`, queries every public declaration in `evidence/AxiomAudit.lean`, checks the complete actual import-header source closure before and after, and rejects proof placeholders or nonstandard axioms. The terminal evidence is `evidence/verification.json`. This author gate is separate from independent peer review.

## Actual construction

For arbitrary `n : ℕ` and `sign : Fin n → Bool`, each old one-kink generator corridor is translated by the real number `4*k`. Its old centers `+1` and `−1` equal the actual finite model's centers `4*k+1` and `4*k−1` with exactly the same Boolean labels. The complete torus parameters are unchanged. The translated corridor avoids every other hole, lies strictly inside the finite outside radius `4*(n+1)`, and is disjoint from every other indexed corridor. No squeezing or port permutation enters these new maps.

A common ordinary adjunction uses all actual local plumbing pieces and the disjoint union of these outside corridors. Its maps to the disjoint union of old one-kink spaces and to the actual finite-kink quotient are open embeddings. These conclusions use the already proved representative-lifting and full quotient-preimage theorem, together with pointwise equations on every complete port torus, rather than assumed saturation or an injective central curve.

The entire old compact center circle lies in the common image: its first half is in the whole local patch and its second half has the actual Bezier outside base in the corridor. The compact tube lemma then gives, for each `k`, an actual positive radius strictly below the protected old tube radius. The corresponding whole closed product is carried through the common homeomorphic image and into the actual finite quotient. It is a closed embedding. Different `k` have disjoint whole images, including transverse edges.

`actualMap_mem_boundary_iff` proves physical-boundary membership on every representative of the common adjunction. Local predicates are identical. Both old and translated outside bases have strictly smaller than their respective outer radii, so boundary membership in this entire region is exactly equality of the unchanged normal norm to the normal radius. Consequently `boundaryTube` is a closed embedding into the literal physical `BoundarySpace`; `interiorBoundaryTube` on the circle times an open disk is an open embedding into that same actual boundary. This is a whole-domain identification, not only a center formula.

`FiniteTubeCoreCoordinates` gives the actual two half-arcs of each center circle and the exact formulas under the whole-space core deformation at every time. `projectedCoreCircle` has target the actual range of the constructed finite core disk; its two half formulas are proved. No orientation of a chosen algebraic basis is inferred from these formulas.

All statements quantify over `Fin n`, so `n=0` is included without an invented index or a nonemptiness hypothesis. In that case the families are empty and their pairwise statements hold vacuously. Radii may vary with `k`.

## Public endpoints

Namespace `Poincare4D.FiniteKinkGeneratorTubes`:

- `isOpenEmbedding_oldMap`, `isOpenEmbedding_actualMap`: actual full common-quotient comparisons.
- `radius_pos`, `radius_lt`, `isClosedEmbedding_tube`, `disjoint_tubes`.
- `actualMap_mem_boundary_iff`, `isClosedEmbedding_boundaryTube`, `disjoint_boundaryTubes`.
- `isOpenEmbedding_interiorBoundaryTube`: actual boundary product neighborhood.
- `coreCircle_first_half`, `coreCircle_second_half`, `coreProjection_first_half`, `coreProjection_second_half`.
- `projectedCoreCircle`, `projectedCoreCircle_first_half`, `projectedCoreCircle_second_half`.

The 90 public declarations split as 11 + 16 + 13 + 20 + 7 + 14 + 9 over the seven sources in dependency order.

## Scope

These are actual finite-kink geometric product tubes. They do not assert preferred zero framing, a free fundamental-group basis, simultaneous generator identification with a chosen graph basis, general Casson-handle standardness, or completion of the four-dimensional Poincaré formalization. Existing canonical one-kink tube and finite-model proofs are reused through their proved APIs. Source structure and several proof patterns are adapted from the earlier frozen two-kink corridor/tube sources; the current finite translation and complete trace equations are independently proved for arbitrary `n`.
