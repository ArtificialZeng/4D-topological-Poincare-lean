# Semantic proof check

The main E3 theorem does not supply any desired geometric output as a hypothesis. Continuity/positivity of w and positivity of scale are ordinary elementary data. The scalar c is arbitrary. In particular there is no assumed proper map, open embedding, tube family or global positive minimum of w.

The open-embedding proof uses actual maps throughout:

1. `(s,z)↦(exp(s),z)` is a product of the exponential open embedding with identity.
2. `(t,z)↦(c+scale*t+‖z‖²,z)` is a homeomorphism with inverse `((t-c-‖z‖²)/scale,z)`. The proof uses scale≠0 derived from positivity.
3. `(t,z)↦(t,univUnitBall(z))` is an open embedding. The literal radial value is `(sqrt(1+‖z‖²))⁻¹ • z`; this equality is used when identifying the composite with `cusp`.
4. `(t,u)↦(t,w(t)•u)` is a homeomorphism of the full product, with inverse `(t,w(t)⁻¹•u)`. Strict positivity supplies nonzero width, so continuity of this inverse is valid globally.

All four maps are defined in the source or are exact existing Mathlib maps. Their composite is the displayed cusp, not an abstract choice of an object with the desired property.

For properness, a compact scalar set K has an upper bound B. Put D=max(B,c+scale+1)−c, S=D/scale and R=1+D. For x=(s,z) in the halfspace and with height(x)∈K, positive scale and exp give `‖z‖²≤D`, while nonnegative norm-square gives `exp(s)≤S`. The inequality `s+1≤exp(s)` gives s≤S. Finally `‖z‖≤1+‖z‖²≤R`, so x lies in the compact rectangle `[0,S]×closedBall(0,R)`. The literal image of the subtype preimage under Subtype.val is `{s≥0}∩height⁻¹(K)`, a closed subset of that rectangle. `IsEmbedding.subtypeVal.isCompact_iff` puts compactness back in the proper domain topology. This works for all unbounded transverse directions, and finite-dimensional compactness is used only here.

The first projection of the closed-halfspace cusp is exactly that proper height map. The cusp is continuous by the already proved open embedding; `isProperMap_of_comp_of_t2` therefore yields its properness. The width may tend arbitrarily rapidly to zero, as demonstrated by the actual exp(−t²) E3 calibration; no width lower-bound argument enters this proof.

The strict image bound follows from height>c and the unit-ball norm inequality multiplied by positive w. At (1,0), zero transverse coordinate gives the exact center. The full source map need not itself be proper on all s∈ℝ, and no such stronger statement is claimed.

The main theorem explicitly specializes E to E3. It neither assumes a dimension-four manifold nor constructs an ambient puncture chart. Applying positive-c height, coordinates and inversion to a given corridor is a separate next geometric composition. All later family/relative-hole obligations stay outside this local theorem.
