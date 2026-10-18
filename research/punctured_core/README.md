# Exact-hypothesis puncture and end inputs

These new modules concern the original benchmark assumptions: a Hausdorff
charted topological 4-manifold `M` and `h : M ≃ₕ S⁴`. No smooth structure,
compactness premise, Euclidean-puncture premise, or new axiom is added.

- `formal435/Poincare4D/BasicTopology.lean` derives compactness, second
  countability, simple connectivity, integral acyclicity of every puncture,
  and simple connectivity of every puncture. It also derives simple
  connectivity and acyclicity of a chart-disk exterior. The sole new local
  construction is a chart disk centered at an arbitrary given point.
- `formal435/Poincare4D/EndNeighborhoods.lean` derives a basis of open
  neighborhoods whose punctures are simply connected and whose complements
  are compact in the punctured manifold. It then proves the standard
  compact-set/loop-contraction formulation of simple connectivity at infinity.
- `Axioms.lean` is the separate transitive axiom audit entry point.
- `dependency-closure.json` records the custom dependency closure for the
  two BasicTopology root imports (44 modules). EndNeighborhoods adds the
  single custom module `Topology/ClosedBall/OpenAnnulus.lean`.

Important source interfaces:

1. `Homology/Spheres/HomotopySphereCompactness.lean`:
   `compactSpace_of_homotopyEquiv_sphere`.
2. `Homology/Punctures/FundamentalClass.lean`:
   `SingularPair.acyclic_compl_singleton_integerCoefficients`.
3. `Manifold/GeneralPosition/ChartDiskComplement.lean`:
   `simplyConnected_acyclic_compl_chartDisk_of_homotopy_sphere`.
4. `Homology/Punctures/ChartDiskRetract.lean`:
   `isChartDisk.isHomotopyEquivInclusion_compl_diskInterior`.
5. `Sphere/SphereSimplyConnected.lean`:
   `simplyConnectedSpace_sphere_of_two_le`.
6. `ClosedBall/OpenAnnulus.lean`: `simplyConnectedSpace_annulus`.

These are inputs toward the original task. They do not provide a Euclidean
puncture or the final 4-sphere homeomorphism. In particular, simple connectivity,
acyclicity, and simple connectivity at infinity are not silently promoted to
homeomorphism without proving the needed four-dimensional theorem.

Verified on Lean 4.35.0-rc3 (commit `470d5ce1400764999581fd26d5d72b00d990b0f4`):
`lake build Poincare4D.EndNeighborhoods` completed with exit 0 and no warnings.
The independent audit of all 15 theorem declarations also completed with exit 0;
every theorem reports only `propext`, `Classical.choice`, and `Quot.sound`.
See `build.log`, `axioms.log`, and `verification.json` for commands, source
hashes, and the compiler's actual output. This verifies these prerequisites,
not the original Poincaré target or a website submission.
