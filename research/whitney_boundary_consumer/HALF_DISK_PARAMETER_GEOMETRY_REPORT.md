# HalfDiskParameterGeometry — final author result

The frozen source `HalfDiskParameterGeometry.lean` has SHA-256
`016308b0bfc391df6674a3fd3fb30a3181d3ef5a5c28b0fc5a3daa1a145aa2cb`.
It imports the actual `HalfDiskParameterMap` and the frozen `HalfDiskCollarDomain`.
No other proof source, environment, reference, or canonical file was modified.

Namespace: `Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter`.
The literal sets are `closedHalfDisk = {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}` and
`openHalfDisk = {z | ‖z‖ < 1 ∧ 0 < z.im}`. The globally continuous inverse
formula is `psi z = ⟨z.re, 2*z.im - sqrt(height z)⟩`.

The actual whole-plane `phi`, not a substituted vertical model, satisfies:

- `psi_phi_of_mem_closedBall` and `phi_psi_of_mem_closedHalfDisk`, the two full inverses;
- `homeomorph : closedBall (0:ℂ) 1 ≃ₜ closedHalfDisk`, with underlying maps exactly `phi` and `psi`;
- `image_phi_closedBall`, `image_phi_ball`, and `image_phi_sphere`, with images respectively `closedHalfDisk`, `openHalfDisk`, and the existing literal `halfBoundary`;
- `phi_lower_semicircle` and `phi_upper_semicircle`, preserving the entire real parameter `x∈[-1,1]`, including both corners. The lower semicircle becomes `(x,0)`, and the upper one becomes `(x,sqrt(1-x²))`.

All assertions follow from the actual map's exact closed-disk formula and explicit norm/square-root inequalities; no domain correspondence or bijectivity is an input. Global continuity/smoothness of the original map is supplied by its author module. This geometry source does not assert that an arbitrary original filling has finite ordinary intersections or is immersed away from its corners.

Official Lean 4.35.0 direct source compilation (session `74676`) and the fresh short author gate (session `74526`) both exited zero with empty source diagnostic logs. All 16 public declarations (four definitions, twelve theorems) were queried and use only the standard three axioms. The seven explicitly tracked source/object/environment/checker hashes were unchanged. Immediate actual map and collar-domain objects were reused; this is not a full recursive dependency rebuild or an independent peer review.

Reproduce with `python3 research/whitney_boundary_consumer/verify_parameter_geometry.py`.
Evidence: `half-disk-parameter-geometry-evidence/verification.json`, `all-public-axioms.log`.
Freeze: `half-disk-parameter-geometry-freeze.json`.
The same-directory object and the separately fresh evidence object are both available for the actual composition consumer.
