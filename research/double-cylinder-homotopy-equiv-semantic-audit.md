# DoubleCylinderHomotopyEquiv: independent semantic audit

Result: PASS for frozen SHA256 `22be444107382c04d4a993fd7d58e75884d32477cfcda84a523b595d3bf52f30`. No source edits.

The cylinder flip reverses the actual cylinder coordinate and exchanges the two actual quotient branches. Its inverse is proved by two-level quotient induction; both reversals cancel, and the original branches are recovered exactly. The resulting homeomorphism does not assume a pushout invariance theorem.

For a closed embedded actual homotopy equivalence, the retraction uses the previously constructed strict free-end retraction. The return homotopy uses the actual all-time free-end-fixed homotopy from `MappingCylinderFreeEndStrong`; this equality is exactly what makes the outer adjunction seam coherent. Joint continuity is proved on the quotient product with the interval. The lower branch stays fixed, giving the stated homotopy equivalence. After the flip, `childEquiv_apply` identifies the forward map with the original child branch, rather than an unspecified equivalent map.

The hypotheses are the actual continuous attaching map, an actual homotopy equivalence for the other leg, and its closed embedding. The module proves this double mapping cylinder comparison. It does not assert arbitrary ordinary-pushout homotopy invariance, manifold structure, framing, or a Casson-handle theorem.

Fresh direct-source Lean checking and eight endpoint axiom queries both exited 0 with no warnings. The queries cover `flip_flip`, `flipHomeomorph`, `returnRep_rel`, `continuous_returnFun`, `returnHomotopy`, `lowerEquiv`, `childEquiv`, and `childEquiv_apply`. Their only axioms are `propext`, `Classical.choice`, and `Quot.sound`. Source plus six dependency hashes stayed unchanged. Evidence: `research/double_cylinder_homotopy_equiv_semantic/verification.json`, `kernel.log`, `axioms.log`, and `AxiomAudit.lean`.

These checks use the preserved Lean 4.35.0-rc3 environment. Official stable 4.35.0 migration is a separate validation gate.
