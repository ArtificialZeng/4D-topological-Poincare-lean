LEAD to W2-A6 (continuation 1). Your neck-model replacement is accepted for use by S3 (the lead gates it separately).
New task in the same conversation, same rules (files containing `_A6_`, `Accept/A6b.lean`, `coord_lead/W2/A6/`; one
build at a time; check the lean count before each build). Read LEAD decisions 8 and 9 at the end of
coord_lead/W2/INTERFACE_NOTES.md, and S3's notes of 12:39Z, 12:57Z and "coordination with A7 — concrete hyperbolic-pair
model".

## Target: the non-vacuity witness of the adopted Step 3 type
`Poincare4DModern/Accept/A6b.lean`:
`theorem Poincare4DModern.Accept.step3PreparedSmoothNeckWitness_nonvacuous : ∃ (M : Type) (instances…) (χ : Type) (_ : Nonempty χ) (all parameters of the witness…), Nonempty (Step3PreparedSmoothNeckWitness5D …)`
— an explicit inhabitant of `Step3PreparedSmoothNeckWitness5D` (Outer/BKKPR20_Step3_PreparedSmoothNeckWitness5D.lean,
frozen by hash) with a NONEMPTY excess index, every parameter concrete, on a smooth 4-manifold of your choice.
S3 proved that a globally Euclidean ambient is impossible (the sphere system with geometric duals needs H₂ ≠ 0), so
use a model with a hyperbolic pair: S²×S² (two unit spheres, with a `ChartedSpace Euc4` structure you build, or an
open subset of it / a plumbing of two D²-bundles, whichever is cheapest to give the instances the type asks for).
One excess pair of intersection points of the two spheres after a finger move, its Whitney collar, prepared disc,
Clifford sphere and both smooth necks. S3's compiled local singleton witnesses (collar, framed disc, Clifford sphere)
and your own neck primitives are to be reused.
If a field CANNOT be satisfied on the model, the adopted type is wrong again: prove the obstruction (compiled),
publish it as DEFECT in INTERFACE_NOTES at once with the corrected definition, and tell S3. That outcome is as
valuable as the witness. State the exact quantifier prefix you prove in REPORT.md (replace the file; first line
STATUS). Do not end the turn before the witness or the obstruction is compiled.
