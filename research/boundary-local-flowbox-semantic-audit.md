# Independent audit: actual local boundary flowboxes

Result: pass. Reviewed frozen `BoundaryLocalFlowbox.lean`, SHA256 `4e6ea31fd8554caed94c6f3217f57d2f2ae42ad57b28109792a7c981bdf4c064`. No source edits were made.

The function `graph` has the stated three affine pieces, with equal values at both joins. The full map `(t,u,v)` to `(sigma,theta1,theta2)` and its explicit inverse are genuine mutually inverse continuous maps on all real three-space. The inverse recovers the mean angle, then `t=mean-sigma`, the graph displacement, and the difference of the two angles. Smoothness of the max-based graph is not assumed.

The actual strict domain is the inverse image of the radial interval and two short angle windows under this homeomorphism followed by actual angle translations. It is open. The phase windows are the proved actual circle open embeddings, and the lateral boundary chart is the proved actual open embedding into the original boundary topology. Their composition is therefore an actual open embedding for every full transverse point in this explicit domain. The physical formula retains both transverse parameters; it does not assert equality of unrelated charts merely from equality on the central curve.

For the conjugating case, the left central segment has phases `(pi/2,pi/2)` and decreasing positive sigma; the middle segment has sigma zero and both phases increasing from `pi/2` to `3pi/2`; the right segment has phases `(3pi/2,3pi/2)` and decreasing negative sigma. The computed physical values are exactly the existing left radial path, actual half-phase path, and signed right radial path. The phase window centered at `pi` contains this entire closed phase arc strictly, so both graph joins are included. The only excluded radial endpoints are the two actual outer ports.

The nonconjugating case has a separate straight product chart with phases centered at `pi/2`. Its two proved zero-section formulas give exactly the original two radial paths with the shared corner included. No constant middle interval is inserted.

The final coverage theorems decompose the range of the actual `Path.trans` formulas. Injectivity of the already proved original local physical path excludes port parameters for an interior path point; the proved zero-section identities then give a genuine chart preimage of that same original point. Both actual local boundary paths are covered at every parameter strictly between zero and one. The proof does not replace the target path with an arbitrarily reparametrized curve.

Scope: the results construct local product neighborhoods of the actual local boundary arc, including its graph corners. They do not assemble transverse overlaps into a periodic tube, prove a solid torus embedding, or compute a global attaching framing.

Independent direct-source Lean check: exit 0, zero warnings. Eight key declarations (the shear homeomorphism, actual open embedding and full physical formula, negative phase/right zero sections, positive open embedding, and both complete interior coverage endpoints) use only `propext`, `Classical.choice`, `Quot.sound`. Four checked source/dependency hashes stayed unchanged. Evidence is in `research/boundary_local_flowbox_semantic/`.
