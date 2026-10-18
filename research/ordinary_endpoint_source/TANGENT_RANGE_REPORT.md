# Actual endpoint tangent-range and boundary direction

`EndpointTangentRange.lean` proves three actual consumers for the endpoint construction.

- `parametrization_tangent_range`: for a genuine centered source partial diffeomorphism and an entire-source literal factorization `f y = F(a y)`, the actual Euclidean range of `DF(0)` equals the original `mfderiv f x` range transported by the fixed Euclidean target tangent-space coordinates. The actual derivative of the inverse source chart is an isomorphism; no tangent-range equality is an input.
- `boundary_germ_first_vector_mem`: from the literal germ `F(real u) = δ(q exp(iu))`, actual differentiation puts `DF(0)(1)` in the disk tangent plane `range Dδ(q)`.
- `boundary_germ_transverse`: if the complete actual source tangent range is not contained in that disk tangent plane, then `DF(0)(i)` lies outside it. This follows from the genuine real basis `(1,i)`, not an assumed preferred coordinate direction.

The source imports the frozen ordinary/boundary constructions and `CleanDiskExitArc`; it does not import the finite clearing consumer or add endpoint data fields. The finite `StartData`/`ExitData` assembly is owned by the root branch.

Official Lean 4.35 whole-source direct check: exit zero, empty diagnostics. Final fresh bounded whole-source and three selected terminal axiom evidence: `evidence-tangent-range/verification.json`; freeze: `source-freeze-tangent-range.json`. No assertion of a complete all-public recursive-header audit is made.
