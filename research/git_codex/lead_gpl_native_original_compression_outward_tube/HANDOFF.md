# Original Row3 compression outward tube

Base `2c9b5812a2fd01df1857e92c78e07f83994b382a` and accepted cap collar `21afd316d5207634414bcda7281f2db0fa383878`. The space in the conclusion is the original corrected three-stage `R2.Complement Q`. The same `R`, port `a`, and frozen torus are used throughout.

## Exact geometric result

- `row3Rim_exists_misses_attach` uses the actual periodic generator tube formulas. In the signed local coordinates `(σ, α, β)` the transverse imaginary parameter has circle phase `exp(β + ε α - κ)`. It has absolute angle below the supplier width. For each second phase a first phase can make this signed phase antipodal. That marked point is missed by the whole closed outgoing tube, including its edge. The common adjunction read handles all other kink indices and excludes the outside branch.
- `row3Block_resident` checks the three actual depth layers. The incoming mark is on the outside piece and the outgoing attachment is missed. The closed images of the other blocks therefore leave a neighborhood in the original depth-one block. The closed patch cover and the open face band then yield `row3Rim_exists_resident`. In this band the second physical radius lies strictly between the normal and port radii. The closed cross forces the first physical radius to be at most the normal radius. The inverse read uses the very same radial scaling as the original inward strip.
- `row3ResidentChart` gives the relative open-target chart with literal normalized source, and `row3Resident_uniform_width` gives a positive uniform width in that source for any compact subset of the resident locus.
- `row3Torus_exists_no_open_chart` applies invariance of domain to the normalized inward coordinates of any hypothetical Euclidean chart. At the retained point the first normalized coordinate has norm one. Every nearby read has first norm at most one. An open Euclidean image would contain points of first norm greater than one.
- `row3CollaredTube_extension_impossible` refutes the exact chart premise of `row3CollaredNormalTube_of_extension`. `row3NormalTube_isEmpty` gives the stronger result for every `TorusCompression` on that exact original torus, including the literal compression and the previously collared one. It uses only the zero-offset source and torus read of `CompressionNormalTube` and works for every proposed width. The argument holds for every second phase and therefore covers the physical lower and upper rims without a change of phase or sign.

## Remaining geometry

The boundary-fixed cap homotopy of the accepted supplier is untouched. The open Euclidean chart needed by the supplied two-sided profile is impossible at the retained marked points in the finite complement. A continuation keeping those points needs a rounding whose image stays on the admitted side and a smooth chart read in the actual ambient atlas. Rank at the cap and the native rounded immersion still require proofs. This scope establishes the topology of the resident face and the obstruction to the existing normal-tube interface.

## Evidence

See `build/VERIFIED.json`, the individual official source-bound receipts and the audit log in `build/`. The original inputs are pinned in `environment/ORIGINAL-BINDINGS.json`, including exact source and receipts from the integrated collar. `environment/NATIVE-BINDINGS.json` records the selected native suppliers, canonical object and source hashes, and retained build evidence. Their canonical cached objects were reused.

The bounded CLI turn exited on its 2,400-second limit. Its final official audit had already started and then completed with exit zero under the Lean guards. Integration checked the recovered final source, log, object and configuration digests directly. No writer or scoped Lean process remained.
