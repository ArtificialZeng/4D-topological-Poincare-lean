# Independent review: entire actual dumbbell in the same sphere

**FINAL PASS.** All 17 public declarations, including the named compact-space instance, in `research/dumbbell_sphere/DumbbellSphere.lean` were read in full and independently freshly checked by `geometry_replacement`. Final source SHA256: `93dfbf16e5486a8793db9638c87598d0d97a35f3eb4ddd3ab249f584d2360467`. No author, canonical, reference or configuration source was edited.

## Semantic review

`dumbbell_mem_sphere` exhausts the actual union of the whole cut tube and both entire co-core products. Sphere containment is taken from the existing proved formulas for the same `CutParentBall.homeomorph`; it is not an added premise and no new placements are chosen. The named `instCompactJoiningSpace` derives compactness from the actual sum-quotient presentation of the joining space. `sphereInclusion` is exactly the previous closed-ball inclusion with its codomain restricted to the unit sphere. Its continuity, closed embedding and both branch formulas refer to those same actual maps. Injectivity is recovered through the known closed-ball inclusion, not assumed for a folding quotient.

The `footBall` maps use the actual `CocoreBall.parameterization` homeomorphism from a Euclidean closed three-ball onto the entire original `Cocore`. The referenced cylinder-to-ball construction is a proved comparison for the actual compact convex cylinder; its boundary predicate includes both height endpoints and the entire normal-disk edge. The complete `range_footBall` equality and actual disjointness are preserved, rather than identifying only a subset or central points.

`endDisk` is the original whole `tubeCutDisk` followed by the inverse ball parameterization. Its closed embedding and complete sphere-boundary membership are proved. The original normal-disk parameter is unchanged. The exact foot/end-disk formulas, both entire tube endpoints and the complete range intersection follow from the already proved actual sphere maps. There is no hypothesis asserting ball recognition, tame attachment disks, local flatness, preferred framing or standard ambient placement.

No mathematical defect or repair request was found.

## Independent formal gate

Official Lean 4.35.0 freshly compiled the complete source into this review's own `objects/DumbbellSphere.olean`, exit 0 with an empty diagnostic log. All 17 actual public declarations were queried, including definitions and the named instance. Only `propext`, `Classical.choice`, and `Quot.sound` were observed.

All 5046 actual import-header source files were hashed; all 5084 source, configuration and review-provenance hashes remained unchanged during the check. The final freeze matched exactly. Forbidden proof tokens and unresolved imports were absent. Hidden package directories were excluded from source lookup, and no author-built `DumbbellSphere` object was used for the fresh checks.

The complete evidence is `evidence/verification.json`, with exact queries in `evidence/AxiomAudit.lean`, empty source log, full axiom log, commands and selected environment, before/after source hashes and fresh object hashes. Final semantic-read hashes are retained separately.

## Scope

The theorem places the actual entire joining adjunction in the same S³, parameterizes its actual co-core feet by genuine closed D³s and locates the complete endpoint disks on their S² boundaries. It does not prove that the entire joining union is D³, local flatness of its combined boundary or of a prescribed ambient marking, standard position of its feet and cylinder, a drilled-slice comparison, preferred longitude, Kirby zero framing or Casson-handle standardness. These remain separate geometric obligations.
