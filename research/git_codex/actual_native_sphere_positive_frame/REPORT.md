# Native sphere positive frames and common coefficient unit

Import `NativeSpherePositiveFrameMain`. The three public theorems in `Poincare4D.ActualNativeSpherePositiveFrame` are `actual_sphere_positive_frame_exists`, `actual_oriented_sphere_plane_coefficient_frame_invariant`, and `actual_native_sphere_plane_coefficient_common_unit`. Each has a full `_literal` counterpart.

- Pointwise frame existence uses the selected reference frame off the equator. At the equator, the two vectors `(-p₁,p₀,0)` and `(0,0,1)` lie in the actual orthogonal complement of the radius. Their genuine lifts through the sphere inclusion derivative give an outward determinant of 1 using the sphere equation.
- For two positive frames at the same sphere point, the original span lemma supplies both columns of the same source change matrix. The two outward determinants and the existing outward determinant factorization prove its determinant is positive. The same matrix changes the actual native sphere columns. The actual plane columns and ambient orientation correction are unchanged. The existing positive-source local sign theorem gives coefficient equality. This part requires only the actual frames, maps, ambient orientation and physical equality.
- At an actual native transverse hit, choose a positive reference frame. The already proved pointwise unit theorem gives its actual coefficient as 1 or −1. Frame invariance makes that single integer the coefficient of every other outward-positive frame at the same hit.

The proof uses pointwise frame existence. Uniformity along an original ledger's family of physical intersections remains a consumer of the same-hit theorem and its own sphere germs.

## Verification

The exact three targets and full expansions were frozen in `c45ace86d9af82bac4c9910c5554c0625be711c1` with source integration `f73e1e9bb44dd2a289c7aef31f8d093a5d35681d`, as confirmed by coordination. The strict binder matches all three raw, literal and public theorem bodies byte for byte.

Six final modules compiled with zero warnings. The gate checked 27 declarations, including 7 private and 9 generated, with 38,067 actual closure constants and 15 named uses. All three exact targets and three complete literals pass. The axiom set is `propext`, `Classical.choice`, and `Quot.sound`. Five inherited Lean runtime mappings are recorded individually.

Eight official compiler calls are retained. Geometry001 lacked the namespace for the existing real inner-product coordinate identity. Core001 had an ambiguity between two names for the same two-dimensional model. The final versions resolve these imports. Two calls failed, 1 historical warning(s) are recorded, and no watchdog limits were hit.

The resolver adds only the two new scope paths before the complete 1,319-path parent resolver. All six own final source, snapshot, object, log, environment and driver bindings pass. The eight selected inherited modules resolve to their parent objects. The legacy IntersectionSignAlgebra receipt binds source, object, snapshot and log, with historical environment snapshot, after-environment digest, driver and watchdog metadata absent. Its current legacy environment is separately pinned. This is author compilation and source binding.

Verification SHA-256 `4952a07325a58c57a7fd713026b12d9451c9ba8c0ef2276e3213cec350ea5b0b`. The packet supplies the frame-independent unit at the actual physical hit. The original signed ledger, group-ring labeling, and full original theorem remain separate consumers.
