# Cubical parameters and exact nested-open consumer — AUTHOR FINAL PASS

All three complete new sources are frozen and passed the official Lean4.35 author gate. This is author verification, not independent review. Nonauthor review of this batch is separately assigned to proper_joint_review. No old mathematical source, canonical/reference file or accepted cache was edited.

## Actual producer and exact conditional endpoint

`CubeParameters.lean` (72 lines) constructs the native homeomorphism
`cubeProductHomeomorph k : ((Fin k→I)×I) ≃ₜ (Fin(k+1)→I)` by the actual one-element function-space homeomorphism and Fin.appendHomeomorph. Both the whole-zero-vector image and its inverse are proved, including k=0. The actual ContinuousMap precompositions mergeParameters/splitParameters carry the original family to the reordered parameter space, with literal value equations, correct vertex values and derived fiberwise injection. No arbitrary parameter map or preasserted homeomorphism is supplied as input.

`CubicalExtensionInput.lean` (35 lines) defines, and **does not prove**, the exact all-k input agreed with root. Its order is k; Ω,U open in E; U≤Ω; original f:C((Fin k→I)×U,E); actual fiber injection; actual values in Ω; original zero-vertex identity; physical C⊂E; compact C; C⊂U. Its output is one compact S:SetΩ, an actual whole-cube family R into Ω-homeomorphisms with joint forward/inverse continuity, R0=id, fixed complement of S and one actual E-open N containing C and contained in U with the original f formula. The definition has generic topological E only to minimize conversions; it does not assert that this input is true for arbitrary E. Root's separate theorem supplies the four-dimensional hypotheses and proves this input.

`TheoremCAdapter.lean` (116 lines) proves the ACTUAL conditional theorem:

```
LashofCubeAdapter.theoremCOpenEuclidean_of_cubical
  (H : LashofCubeAdapter.CubicalExtensionInput Poincare4D.Euclidean4) :
  LashofHandleContract.TheoremCOpenEuclideanInput
```

The condition H remains explicit. The proof does not treat its definition as a proof of the wanted extension. It performs all source/parameter/target conversions and establishes exactly the original frozen contract, with no change to that contract.

## Source and geometry checks

For an actual U:OpensΩ, flattenOpen is the ACTUAL open image of U under Ω's subtype inclusion into E. Openness is derived from the original open embedding. nestedOpenHomeomorph reuses native IsEmbedding.homeomorphImage and proves that both directions preserve the same physical point in E. No normed group, vector-space, boundaryless manifold or smooth atlas is assumed on Ω.

The original compact C:SetΩ is mapped to Cabs=Subtype.val''C in E, with actual compactness and Cabs⊂flattenOpenΩU derived. The original total injection is applied at the SAME parameter to prove fiberwise injection; h.eval and the actual inverse source homeomorphism define an E-valued continuous family on the flattened source. Parameter merging uses the actual inverse cube homeomorphism. Values in Ω and the full-zero normalization are proved from the original h, not assumed for a newly invented family.

H is called at k+1. The resulting R is pulled back along the actual cubeProductHomeomorph. Its same S is retained literally. Joint forward/inverse continuity is actual composition. These maps define a true total homeomorphism on ((Cube k×I)×Ω), with its actual inverse and exact parameter preservation. The zero vertex follows from the proved whole-zero parameter equation.

The common physical E-open N is pulled back to an actual Ω-open V. The proof of V≤ORIGINAL U uses the actual flattened image witness; original C⊂V follows from the original physical compact image. The final source-lift equality is proved using the actual nestedOpenHomeomorph inverse identity, so the final formula is with the SAME original h and original nested point. Subtype.ext returns the exact Ω equality. No extra source/image containment certificate, arbitrary inverse, desired G, open image, onto or final germ is inserted as a premise.

## Author mechanical evidence

Session7221 DONE0: fresh3 from an empty own object directory, all mathematical compile logs empty and no diagnostics. Native scan with exporting disabled checks every actual module-owned constant, including all private/generated categories:

| Module | All compiled | Public | Internal | Private |
|---|---:|---:|---:|---:|
| CubeParameters |14|12|2|0|
| CubicalExtensionInput |3|1|2|0|
| TheoremCAdapter |8|6|2|0|
| Total |25|19|6|0|

Every constant has only propext/Classical.choice/Quot.sound and passes own-axiom/unsafe/partial/implemented_by rejection. Checking a definition of an unproved proposition does not assert that proposition; verification metadata explicitly says the cubical input and full TheoremC are NOT proved by this batch.

Actual loader agrees exactly with recursive source headers: **5,177 modules =3 fresh targets +1 accepted research prerequisite +5,173 old native prerequisites**. The one research prerequisite is the actual nonauthor ROOT_ACCEPTED LashofHandleContract object (the earlier review covers79 owned declarations, not a proof of its deep-input definitions). It is reused read-only; no author/development target fallback occurs. Its33 locked acceptance artifacts and every actually selected old source/primary/cache-family identity match its accepted provenance.

The old native subset comprises2 canonical,128 vendored-reference,3,387 package and1,656 toolchain modules. These are precise selected/reused modules, not newly rebuilt sources or a claim of current whole-project size. **56,320** tracked hashes are unchanged before and after. Native loader and axiom logs contain intentional printed records; the three mathematical compile logs are empty. No default Lake run or canonical promotion was performed.

The retained development attempt logs show the initial implementation errors. The final fresh3 gate had no failed stage, warnings or fallback. All three final bodies and passing gate files now stop; the earlier individual CubeParameters freeze is unchanged.

## Identities and remaining scope

- CubeParameters: e4dc17484ca04e41d9e18581e1d3236f3d810e39546bee1bd1d09ec30f6fcc88.
- CubicalExtensionInput: 3d4d57c1424d68c7634fbd68f73fbfc97c735da5f9afcc880703f61b552f504a.
- TheoremCAdapter: 698a7d359e1471983dff2194233fc3b1b9eaa7c22945f16b87e696997a1322c8.
- Author verification: eacd7fc12322bde69ca3575a64a493ab5aee12cf5b094e633c9dc8b110fa7784.

Root separately proves the actual all-k input from the local section, one-parameter extension, finite cover, normalization/restore and parameter induction, and then calls this adapter. That independent new root theorem is not part of this author's proof scope. No full Theorem C, Theorem B, open immersion, smoothing or Poincare result is asserted by these three adapters alone.
