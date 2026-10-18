# Cylinder torus homeomorphism — frozen author handoff

Status: **AUTHOR FINAL PASS**. The new source is `CylinderTorusHomeomorph.lean` (137 lines), SHA256 `a759881bba78ee5f21a13ec77dad3004fddcd59dcdab6339e92b038257b1c025`. No further source edits are planned. The gate is author integration, not an independent review of this author's sources.

The exact inputs are `m : ℕ`, a Hausdorff parameter space `P`,
`h : C(P × Cylinder (TorusBase m), ℝ × TorusBase m)`, fibrewise injectivity of `h`, `0 < δ`, `δ ≤ 1/72`, and pointwise height error at most `δ`. `TorusBase m = Fin m → AddCircle 8`; `FullTorus m = AddCircle 8 × TorusBase m`.

The main outputs in namespace `EdwardsKirbyPeriodization` are:

- `cylinderTorusMap`: the same actual continuous quotient family, with source-interior openness derived from the original injection.
- `surjective_cylinderTorusMap`: onto the entire original torus, obtained using actual torus charts and existing manifold invariance of domain.
- `cylinderTorusHomeomorph`: the actual map promoted to a homeomorphism for each parameter; `cylinderTorusHomeomorph_on_cylinder` gives its exact formula on the full original closed cylinder.
- `cylinderTorusInverse`: inverses jointly continuous over `P`, with both inverse equations and equality to the actual homeomorphism inverse.
- `cylinderTorusHomeomorph_eq_refl_at` and `cylinderTorusInverse_eq_identity_at`: the raw identity-at-parameter input produces true output identity everywhere.

`cylinder-torus-evidence/objects/` contains all eleven freshly compiled research modules. Its `environment.json` is usable as the exact recorded build environment. Native package/reference/toolchain caches are reused read-only; all old object fallbacks for the eleven research modules were removed. The gate completed session82085 DONE0: fresh11 full-source zero diagnostics, all215 compiled constants standard three axioms only, own30/15public, real5553 headers/5542 old objects/57591 stable hashes. Full compiled lists and loader paths are in the evidence directory.

The ten fresh prerequisites are CompactEmbeddingFamily, ParametricConjugation, CylinderImageStrip, CylinderStretch, CylinderStretchControl, CylinderOrbitFibers, CylinderPasting, CylinderQuotient, CylinderInteriorOpen and CylinderIdentity. This run freshly rebuilds them as dependencies; it does not replace or inflate their earlier semantic review roles. Some were written by this author, some by other agents.

Remaining E–K work is upstream of this stated family: construct the paper's actual cylinder/conjugation data from the original ambient deformation and preserve the relevant relative conditions. This result does not provide that earlier geometric input or the full E–K/open-immersion/four-dimensional terminal. No canonical or prior frozen source was edited in this task.
