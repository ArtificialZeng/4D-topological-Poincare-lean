# Proper domination transports end control

`simplyConnectedAtInfinity_of_proper_domination` proves: if f:X→Y and g:Y→X are proper continuous maps, and g∘f is homotopic to idX through a homotopy proper on the entire closed time cylinder, then simple connectivity at infinity of Y implies that of X. It uses the existing loop-avoidance definition from `Poincare4D.EndNeighborhoods` without changing it. No separation, manifold, dimension or recognition assumption is added.

For compact K in X, take the compact inverse image g⁻¹(K), its SCI enlargement L in Y, and the enlargement K ∪ f⁻¹(L) ∪ snd(H⁻¹(K)) in X. The last term controls the entire homotopy uniformly in time. A loop outside this enlargement maps to a nullhomotopic loop in Y avoiding g⁻¹(K), and its image under g contracts in X\K. The native path-homotopy naturality square handles the moving basepoint and transports this contraction back to the original loop, still within X\K.

The intended consumer is the actual Freedman cobordism W under construction in the parallel worker. Once a genuine proper domination of W by the original puncture is constructed, this theorem supplies W's SCI from the already proved puncture SCI. It does not construct that domination or W, and it is not a recognition theorem.

Official Lean 4.35.0 full-source compile has zero diagnostics; both public declarations use only the standard three axioms. Author fresh check: `bundle-evidence/verification.json`. Independent fresh source and semantic review: `../proper_end_transport_peer_review/REPORT.md`. Both use existing library objects with recorded source/import/cache hashes; neither rebuilds all transitive libraries. The source is frozen in `bundle-source-freeze.json`.
