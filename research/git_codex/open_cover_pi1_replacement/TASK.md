# Open-cover fundamental-group replacement

Exclusive Codex scope. No existing proof, Git, index, task state, or synced reference edits.

For open U,V in an arbitrary topological X with U ∪ V = univ and a point y in U ∩ V, retain PathConnectedSpace U, V, and U ∩ V. From bijectivity of the actual inclusion-induced FundamentalGroup.map(interToRight U V) at y, produce bijectivity of the actual inclusion-induced FundamentalGroup.map(subsetToAmbient U). Prove both injectivity and surjectivity without assuming simple connectivity or a desired target isomorphism.

Reuse DifferentialGeometry.Topology.VanKampen.Based.fundamentalGroup_isPushout and Poincare4D.ComplementMeridians.pushout_surjective_and_kernel. The latter already computes the complete kernel as normalClosure(f '' ker g); no new Van Kampen framework is needed. Expose the canonical common-basepoint statement and its genuine arbitrary-U-basepoint consequence using existing path transport.

Native actual cover geometry belongs to root; punctured three-ball model belongs to DS109. Neither is an input silently supplied here. This result does not assert original working-middle simple connectivity, global Whitney disks, DET, cancellation, a product, or the original Poincare theorem.

Official Lean 4.35.0. Existing core_complement_meridians development environment/compiled objects reused unchanged, with own objects prepended. Compile only owned source and owned Audit.

Parent-requested second topological producer: PathConnectedSpace X + open cover + IsPathConnected(U ∩ V) produces PathConnectedSpace U. No PC(V) is necessary for this isolated topology lemma. Reuse existing full-groupoid Van Kampen extension into the discrete groupoid of actual U path components. The final combined bijection and SC corollary internally derive PC(U), retaining actual PC(V) and overlap PC for the based group pushout.
