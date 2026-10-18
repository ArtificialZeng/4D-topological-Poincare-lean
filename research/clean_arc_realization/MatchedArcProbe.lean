import ExitEndpointPatch
open scoped ContDiff Manifold
open Poincare4D.CleanArcRealization
#check mfderiv_eq_fderiv
#check IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
#check IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe
#check ContinuousLinearEquiv.prodCongr
example {F : FourSpace → FourSpace} {p : FourSpace}
 (h : IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F p) :
 Function.Injective (fderiv ℝ F p) := by
 simpa only [mfderiv_eq_fderiv] using (h.mfderivToContinuousLinearEquiv (by simp)).injective
