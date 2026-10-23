# Exact proposed continuation: actual block mapping-cylinder realization

Do not begin before assignment. Original theorem fragment: Freedman 1982 p.379, first paragraph after Diagram 2.6. Frozen target: `source/ReembeddingCoreTarget.lean`, `Poincare4D.ActualReembeddingContract.actualBlockMappingCylinderTarget`.

Input: only `n : ℕ`, `sign : Fin n → Bool`. All block, physical boundary, full corrected negative marking and core objects are the existing literal ones.

Output: a `BlockMappingCylinderPresentation sign`; all six fields must be proved. The literal positive domain is `closure(boundarySet \ negativeFace)`. Do not replace it with a nicer parameter model without proving its equality/homeomorphism and pointwise maps. Do not replace the requested cylinder homeomorphism by the already available strong deformation retract. Zero-kink and arbitrary finite signed-kink cases must be retained.

First useful source-level substeps:

1. Prove the actual closure/corner description from original outside/local boundary coordinates and all port identifications.
2. Construct the projection to the same actual core. Existing `FiniteKinkRetraction` is reusable, but do not assume its homotopy gives a bijective cylinder realization.
3. Prove the proposed cylinder realization is continuous and bijective, then obtain its homeomorphism using actual compact/Hausdorff facts. Establish the core/free-end pointwise identities and entire negative-face equality.
4. Keep piecewise-smooth enhancement as a separately explicit obligation; topological completion alone does not close the p.379 full statement, 4.4, or 5.1.

Next genuine consumer after completion: B's uncapped `Stage T n` and `stageBlock`, with connecting cylinders of every child's original marked core circle. A union of just core-disk ranges is not the required multi-stage spine. Root chooses the later relative smooth reembedding decomposition.
