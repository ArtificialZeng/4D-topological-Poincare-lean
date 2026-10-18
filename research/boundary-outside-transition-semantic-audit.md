# Independent audit: whole port/outside transition

Result: pass. Reviewed frozen `BoundaryOutsideTransition.lean`, SHA256 `2b7d7739641f94f83bc96dd24251dfb65e81418fcda58b52c1f16c9042f1ff56`. No source edits were made.

The source is the strict high side selected by the actual norm of the port Cartesian base, not by the central path parameter's sign. The base transition is the actual whole-plane port homeomorphism, translation by the actual marked center, and the inverse outside Cartesian homeomorphism. Its inverse explicitly subtracts that center and uses the proved port base inverse. The normal angular parameter is retained unchanged, including all nonzero transverse values.

For every base in the actual small annulus with norm strictly above the port radius, the translated base has norm strictly below the actual outer radius and lies strictly outside both deleted holes. The own-hole inequality is the norm test; the other-hole inequality uses the actual center distance two and the concrete annulus upper bound. Conversely, an outside-chart base already strictly avoids both holes, so its shifted norm is strictly above the port radius. The outside overlap therefore needs only the same actual annulus condition. Both overlap subsets are proved open.

The displayed mutually inverse maps give an actual homeomorphism between precisely these two overlaps. The proofs reconstruct both Cartesian components and keep the angular component exactly. The actual global boundary map equality follows from the high-side seam formula and equality of both outside coordinates. It holds on the entire overlap, not only on the central arc. The uniqueness theorem and full image equality are consequences of this actual coordinate equality and the previously proved outside chart injectivity.

Scope: this is an actual full transverse overlap homeomorphism. The L-corner base homeomorphism is topological and nonsmooth at its corner; no smooth transition, periodic product, return-map identity, solid torus, or framing conclusion is inferred here.

Independent direct-source Lean check: exit 0, zero warnings. Eight key declarations (geometric strict margins, overlap homeomorphism and full range, both inverse identities, full actual chart equality, uniqueness, and full image equality) use only `propext`, `Classical.choice`, `Quot.sound`. Five checked source/dependency hashes stayed unchanged. Evidence is in `research/boundary_outside_transition_semantic/`.
