# The complete actual cut generator tube lies in S³

Author batch **FINAL PASS**, two frozen proof sources / 18 public declarations, official Lean 4.35.0. Only research files in this directory were authored; canonical 442, all previous frozen proofs, and reference sources were unchanged.

`CutTubeBoundary.lean` proves the entire `CutGeneratorLift.cutFamily`, and hence the entire `I × CutGeneratorLift.NormalDisk negative` tube, has extended-cross gauge exactly 1. This is a derived geometric statement, not a boundary premise. The local pieces use their actual `localBoundary` property, which gives both physical-coordinate norms at least the short radius. The outside pieces use their actual normal norm equal to the short radius; the genuine half-outside collar inverse preserves that complete normal parameter. The absorption map then gives the actual straight or signed-swapped arm. All four quarter paths are covered using their exact path-range union. This proves the frontier statement and `ballTube_mem_sphere` for the same `CutParentBall.homeomorph`, including the closed transverse-disk edge. `ballTube_boundary_formula` records the literal normalized Euclidean coordinates.

`SphereCutTube.lean` defines `sphereTube` by giving that same actual map codomain `sphere (0 : ClosedCrossBall.E4) 1`. It proves a closed embedding, exact complete endpoint disks in the existing `CutParentCocore.sphereCocore`, the endpoint-only membership equivalence, and the complete range intersection for each co-core copy. No new marking or tube is chosen.

Stable namespace: `Poincare4D.CutTubeBoundary`.

Useful public endpoints:

- `cutTube_cross_frontier negative p`
- `ballTube_mem_sphere negative p`
- `ballTube_boundary_formula negative p`
- `sphereTube negative : C(I × NormalDisk negative, sphere (0 : ClosedCrossBall.E4) 1)`
- `isClosedEmbedding_sphereTube negative`
- `sphereTube_zero negative w` / `sphereTube_one negative w`
- `sphereTube_mem_sphereCocore_iff negative b t w`
- `sphereTube_intersection_sphereCocore negative b`

The only imports outside this two-source batch are canonical modules from the verified 442-module environment. A preliminary exploration rebuilt the co-core source separately because its old ordinary object retained a historical raw import; the final frozen source uses `Poincare4D.CutCocoreCoordinates` and the final author gate has **no raw dependencies**.

The author gate freshly compiles both whole sources into `objects/`, then queries all 18 public declarations, including every definition and theorem. `evidence/verification.json` records exit 0 and empty source diagnostics, only `propext`, `Classical.choice`, and `Quot.sound`, 5,042 actual import-header source hashes and 5,078 tracked source/configuration/provenance hashes unchanged, no forbidden proof tokens, no unresolved imports, and exact source-freeze agreement. Exact queries and logs are retained. Run `python3 research/cut_tube_boundary/verify.py` from the workspace root to repeat it.

This batch does not identify the tube or the two co-core products with standard marked balls/arcs in S³. It proves neither local flatness of their combined boundary nor a Kirby zero-framing comparison, preferred longitude identification, or Casson-handle standardness. Those obligations remain distinct from actual sphere containment and exact intersection control.
