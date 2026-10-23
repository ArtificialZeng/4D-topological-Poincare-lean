# Actual signed plumbing cylinder

Task: CX-ACTUAL-PLUMBING-MAPPING-CYLINDER. Author: Codex, agent `original_clearing_milestone_review`, acting here as proof author, not independent reviewer.

## Exact result

The frozen `signedPlumbingCylinderTarget` is proved without additional premises. For each sign, the original intrinsic local boundary times `(0,1]` is homeomorphic to the complement of the two original axes in `GlobalSelfPlumbing.LocalPatch`. The homeomorphism is pointwise the reverse of the already existing `GlobalPlumbingRetraction.localHomotopy`, not a newly selected deformation.

The carrier is the existing signed plumbing quotient and its existing `KinkyPlumbing.closedPlumbingHomeomorph`. No capped finite window, replacement cell, or unproved embedding is used.

## Proof and exact consumer API

Namespace: `Poincare4D.ActualPlumbingMappingCylinder`.

- `PlumbingCylinderRadii`: in the actual cross with radii `r = 1/8`, `R = 1/4`, the original positive boundary has minimum coordinate norm `r`. The original coefficient is exactly `2*(a-r)/a` on that boundary.
- `PlumbingCylinderModel`: the forward radius at time `s` is `(2-s)*a-(1-s)/4`; recover time by `min(norm z,norm w)/r`, and recover each boundary radius by `(a+(1-s)/4)/(2-s)`. Both complex coordinates are scaled by these recovered radii, retaining their original phases. `modelInverse_forward` and `modelForward_inverse` prove full coordinate inverses, not just equality of moduli.
- `PlumbingCylinderHomeomorph.modelHomeomorph`: continuity of these explicit maps, including their division denominators, yields the actual cross homeomorphism.
- `PlumbingCylinderTrajectory.modelRay_eq_homotopy`: for every time in the closed interval, the explicit map equals the original homotopy at the complementary time.
- `PlumbingCylinderSigned.signedPlumbingCylinder`: transports that homeomorphism through the original signed quotient. `signedPlumbingCylinder_eq` is the pointwise formula. `signedPlumbingCylinderTarget_holds` closes the frozen target.
- `boundaryProjection` is the original local homotopy at time 1, taking values in the actual axes. `cylinderRealization` is continuous on boundary × the entire closed unit interval, including zero. The zero endpoint is exactly this projection; the unit endpoint is the original boundary point.
- `PlumbingCylinderFibers.cylinderRealization_eq_iff`: two cylinder points have the same image precisely when both times are zero and their original projections agree, or their original boundary points and times are both equal. In particular there are no positive/zero cross-identifications.
- `cylinder_port` and `cylinder_port_normal` retain all actual signed port parameters, with the normal coordinate exactly multiplied by cylinder time.
- `actual_port_seam`: after the original quotient inclusions, the reverse local and outside homotopies agree on every full original signed port, at every closed-interval time.

Immediate consumer: `actual_kinky_block_mapping_cylinder`, whose author is assembling the original finite block using these local results and root's independent actual outside-normal cylinder. The already proved corner identity is in `actual_kinky_block_corner_identity`; it is not reproved here.

## Mathematical boundary

This package proves the local signed cylinder coordinates and their actual port/fiber compatibility. It does not itself construct the whole finite block's mapping-cylinder homeomorphism, prove piecewise smoothness of that presentation, or prove Freedman Theorems 4.4/4.5/5.1, arbitrary Casson standardness, DET, Whitney disk embedding, or the original four-dimensional topological Poincare theorem.

The original retraction need not be constant on its own homotopy trajectories. No such false extra condition is assumed or used. The mapping-cylinder zero-time relation uses the boundary projection, and the positive-time coordinates have the explicit inverse proved here.

## Verification

See `VERIFICATION.json` for the exact source-bound bounded build receipts, literal raw consumer check, owned declaration axiom audit and safety gate. Failed attempts and their source snapshots are preserved. No supplier rebuild, foreign mathematical edit, new model invocation, or remote push was performed.
