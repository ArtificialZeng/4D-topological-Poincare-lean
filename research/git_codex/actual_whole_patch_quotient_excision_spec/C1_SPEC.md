# Actual whole-patch quotient coordinates; exact C1 contract

Inputs are the literal ClosedBoundaryTwistPatch.completePatch F : Plane→Four and its Q(q)=Four/range(DF(q)), with the already proved scalar τ (1/4<τ<3/4, flatTime τ=1/4, positive derivative). q0=(τ,1/4). No caller-provided full normal frame or desired boundary degree.

## Frozen raw output to implement

Produce a family R : Plane → (Four →L[ℝ] ℂ), continuous on the WHOLE rectangle [0,1]×[0,2], such that for EVERY q in that rectangle:

* ker(R q)=range(fderiv ℝ completePatch q), and R q is surjective;
* there is a continuous real-linear equivalence E_q : Q(q) ≃L[ℝ] ℂ with E_q(Quotient.mk w)=R q w for EVERY original w;
* at q0, R q0 w = Complex.mk ((reading q0 w).1) ((reading q0 w).2) for every w (exact normalization to the existing actual positively oriented e2/e3 quotient basis, not an arbitrary sign);
* the actual section f(q)=R q e1 is continuous and f(q)=0 iff q=q0 on the rectangle.

Produce ε>0 and the actual global-coordinate loops c_r(z)=R(q0+(r Re z,r Im z)) e1 for every 0<r<ε; all circle points lie in rectangle interior and aCoeff≠0, each c_r is nonzero and integerWinding(c_r)=−1. Reuse NegativePatchSelected/Main; do NOT reprove local derivative/remainder/winding calculation. The transition L(q) : ℂ→ℂ is explicitly L(q)(x+iy)=R q (x•e2+y•e3). On aCoeff≠0 it is invertible, continuous and L(q0)=id; prove R q w=L(q)(complexify(reading q w)). The contraction L((1−t)q+t q0) supplies an actual nonzero homotopy from the global-coordinate loop to the existing local loop. This derives the local winding in the new genuine whole-patch coordinates; it is not an additional desired-index premise.

Require the raw existential producer for selected τ internally as a final expanded consumer. It is acceptable to first prove all-τ form with the existing scalar premises. Both no-success-input targets freeze and compile before Core.

## Reuse route and genuine model issue

The existing `ActualSmoothNormalTrivialization.actualSmoothNormalCoordinatesTarget_holds` and `exact_raw_global_smooth_trivialization_consumer` produce native quotient coordinates from raw smooth d, compact contractible S, rank and interiority. They are specialized to d:ℂ→X with JFour/EuclideanHalfSpace4 native structure. The C2 Four is Fin4→ℝ; do not assert definitional equality or give it a false native instance.

A legitimate concrete adapter is d(z)=⟨![exp(Re z), F(re z,im z) 1, F(re z,im z) 2, F(re z,im z) 3], exp_positive⟩ in EuclideanHalfSpace4 (using the actual WithLp/EuclideanSpace linear equivalence). Its first original F coordinate equals Re z. Derivative transport is the explicit invertible diagonal D_z=diag(exp(Re z),1,1,1) after the fixed complex↔Plane and Four↔EuclideanSpace equivalences. Prove native smoothness/interiority, actual derivative equality and quotient isomorphism; e1/e2/e3 are unchanged under D_z. Then apply the ALREADY PROVED native frame producer over the original rectangle, and pull back the actual quotient readings. Constant postcomposition normalizes at q0. A different genuine direct quotient-bundle proof is allowed, but no assumed frame/global reading and no transferred topology that declares the conclusion true.

This adapter/global coordinate producer is the substantive task. Do not consume the rational reading at a=0, and do not claim arbitrary fderiv/mfderiv quotients coincide without the proven diagonal transport.

## Independent consumer and exclusions

DeepSeek DS-209 independently constructs the radial rectangle boundary and nonzero homotopy from any small circle to that entire boundary for a continuous f with one zero at q0. C1 does not prove that rectangle excision again. Once both packets exist, f(z)=R(re z,im z)e1 is the literal consumer and boundary winding is −1. The same pointwise global coordinates are used on small and outer loops.

C2 independently constructs the SAME original Whitney collar/sheet adapted native room. This task does not insert the patch, identify new and old global normal bundles, or prove the actual prescribed wholeWhitneyBoundary integer changes by ±1. Those are separate remaining geometric and gluing obligations. No global Freedman/Casson/DET claim.

## Provenance

C2 actual geometry/quotient/section zero: author 1c635c00209ac0c04835e61b81e70a24ffe9a871, scope actual_closed_boundary_twist_patch, ClosedPatchTarget/PatchActualQuotient/PatchZeroDifferential.
C1 actual local index: author 16e31b1d98c6177a3cdcb709b5eed265f8dcdd97, actual_negative_local_winding; actual oriented quotient index−1, not whole-boundary claim.
Native global frame/trivialization: C3 actual_smooth_normal_trivialization/source/SmoothCoordinatesTarget.lean:54–82 and SmoothCoordinatesMain/Consumers.lean; consumes CD actual_smooth_normal_frame_approximation.
Integer homotopy and coordinate naturality are already proved in actual_integer_framing_obstruction/WindingTwists and CD actual_framing_coordinate_naturality. This packet adds genuine actual coordinates and their exact comparison, not another axiomatized winding theorem.
