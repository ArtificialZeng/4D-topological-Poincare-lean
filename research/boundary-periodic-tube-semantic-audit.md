# Independent semantic audit: actual periodic boundary tube

Reviewed frozen source `formal435/Poincare4D/BoundaryPeriodicTube.lean`, SHA-256 `287e8e6ebc98eddce14ee456d3087be41b58cb246e67fa36d42cfbf2b18febc4`. No source was edited.

Result: **pass within the stated actual-plumbing scope**. No repair recommendation.

- The circle-surjectivity argument chooses an actual interval representative. The cases 0 and 1 give the same false port modulo period 1; 1/2 gives the true port. The remaining representatives belong to exactly one of the two strict arc interiors. Thus every point of the entire central circle receives an actual inverse neighborhood; neither join is omitted.
- Both seam inputs are actual open embeddings of the same complete periodic family. Their source/target patch equality retains every transverse parameter and the genuine right-side time reversal. The near-port inequalities are imposed on an actual open patch containing the center and force the low-side phase/radial formulas; no local inverse is assumed at the tube endpoint.
- `exists_closedDisk_tube` supplies `core_mem_inverseLocus` to the previously conditional disk-restriction theorem. Its final signature has only the concrete plumbing sign as input. Actual core injectivity is supplied by `BoundaryPeriodicCore`, rather than by a tube constructor field.
- The compactness argument first obtains a common open transverse product on which the actual periodic map is an open embedding. Actual complex plane coordinates then provide a positive smaller closed disk contained in that open transverse set. The constructed disk map is injective and continuous from a compact source into the actual Hausdorff boundary, hence a closed embedding.
- Restricting that same actual disk map to its open disk interior is an open embedding into the actual boundary. Its image really contains the prescribed complete center circle, not just individual arc pieces.
- The center equality is pointwise with the already constructed actual `coreCircle`. The final whole-space generator assertion is equality to the forward map of the already proved homotopy equivalence into the actual compact plumbing space; no generator premise is introduced or changed.

The result is an actual topological solid-torus neighborhood in this explicit plumbing boundary, with an open interior and a marked central generator. This review does not identify it with any separately specified attaching framing, prove an infinite Casson-handle standardness statement, or claim the four-dimensional Poincare endpoint.

Independent verification: fresh direct-source Lean check and eight key public axiom queries both succeeded with zero warnings. All dependencies of those queries use only `propext`, `Classical.choice`, and `Quot.sound`. The reviewed source and eleven relevant dependency-source SHA-256 hashes were unchanged before and after verification. Evidence: `research/boundary_periodic_tube_semantic/{Axioms.lean,kernel.log,axioms.log,verification.json}`.
