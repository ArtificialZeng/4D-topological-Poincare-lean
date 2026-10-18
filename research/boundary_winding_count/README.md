# Actual boundary winding and geometric signed count

`BoundaryWindingCount.lean` has nine public declarations. Author and
independent full-source gates pass under official Lean 4.35.0. Each gate
freshly compiles all three new raw dependencies and this entire source,
then queries every public declaration. All source diagnostics are empty,
all queries use only the standard three axioms, and all tracked hashes
are unchanged. See `evidence/verification.json` and
`../boundary_winding_count_peer_review/REPORT.md`.

The boundary map reads the actual bounded normal field at every point of
the canonical outer source circle, with values in the punctured normal
disk. Its peripheral parallel is proved pointwise equal to the boundary
of the actual pushed disk in the original quotient manifold.

When two such boundary maps have a common base value and equal native
winding, the punctured-disk loop classification constructs a genuine
nonvanishing boundary homotopy. The established normal index invariance
then proves equality of the actual finite signed intersection counts.

For a positive real reference normal parameter, the previously computed
corrected winding (`+2` for negative plumbing, `-2` for positive plumbing)
implies zero count for every admissible field in that boundary class.
The actual peripheral curve is also homotopic to the corrected peripheral
curve through the complement of the actual immersed core. The reference
loop is identified with the previously computed actual boundary loop;
the winding is not assigned by definition.

This route uses actual loop classification and boundary homotopy. It does
not assume the still unproved general ball-degree equals native-winding
comparison. The assumptions remain explicit: a bounded continuous field
on the single-kink source disk, the prescribed nonzero values on both full
hole neighborhoods, nonzero boundary, finite regular zeros, and the stated
base-value and winding conditions. This is not arbitrary ambient
perturbation invariance, ambient isotopy, a complete preferred-framing
comparison, or the original four-dimensional Poincare endpoint.
