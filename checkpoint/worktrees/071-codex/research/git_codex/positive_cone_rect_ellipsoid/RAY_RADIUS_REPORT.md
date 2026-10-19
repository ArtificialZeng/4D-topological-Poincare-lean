# Original rectangular ray boundary

Official Lean4.35.0: RayBoundaryRadius and AuditRayRadius pass with zero warnings;
all 16 new owned declarations, including generated declarations, have only the
standard three transitive axioms. Exact receipts/source hashes are in
ray-radius-verification.json and full output in ray-radius-axioms.txt.

The raw c4e2d93a proof files are unchanged. The new radius is the literal
sqrt(energy w)/gauge r₀ h w off the origin, with origin placeholder r₀. It is
positive, invariant on the original anisotropic rays, continuous away from the
origin and bounded above by sqrt(r₀²+2h). The precise equivalence
sqrt(energy w) ≤ rayRadius r₀ h w ↔ w∈rectangle r₀ h is proved. The origin
placeholder is not claimed continuous.

This supplies the actual positive source radius and strict outer-radius gate
for the separately proved one-dimensional compact radial collar. It is not yet
the cone pullback, joint continuity of that pullback, or a finite native patch.
Those are the next actual consumer; no desired comparison is an input here.
