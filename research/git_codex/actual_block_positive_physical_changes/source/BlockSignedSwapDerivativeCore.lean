import BlockPositivePhysicalTarget
import Poincare4D.PlumbingPushOffLocalSigns

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBlockPositivePhysicalChanges
open Set Function
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)
open FiniteKinkPorts (center)

variable {n : ℕ}

/-- The exact CP3 left-to-right plumbing transition has the native signed swap
as its linear part; the original port centers contribute only a translation. -/
theorem plumbSwap_affine (sign : Fin n → Bool) (k : Fin n) :
    plumbSwap sign k = fun p : Ambient => KinkyPlumbing.signedSwap (sign k) p +
      (center (k,true), -KinkyPlumbing.planeTwist (sign k) (center (k,false))) := by
  funext p
  calc
    plumbSwap sign k p =
        ((KinkyPlumbing.planeTwist (sign k) p.2,KinkyPlumbing.planeTwist (sign k) p.1) : Ambient) +
          (center (k,true),-KinkyPlumbing.planeTwist (sign k) (center (k,false))) := by
      change (center (k,true) + KinkyPlumbing.planeTwist (sign k) p.2,
          KinkyPlumbing.planeTwist (sign k) (p.1-center (k,false))) = _
      apply Prod.ext
      · exact add_comm _ _
      · change KinkyPlumbing.planeTwist (sign k) (p.1-center (k,false)) =
          KinkyPlumbing.planeTwist (sign k) p.1 + -KinkyPlumbing.planeTwist (sign k) (center (k,false))
        rw [map_sub,sub_eq_add_neg]
    _ = _ := congrArg (fun q : Ambient =>
      q + (center (k,true),-KinkyPlumbing.planeTwist (sign k) (center (k,false))))
        (KinkyPlumbing.signedSwap_apply (sign k) p).symm

/-- The actual inverse transition has the same signed-swap linear part, with
the two original port centers exchanged. -/
theorem plumbSwapInv_affine (sign : Fin n → Bool) (k : Fin n) :
    plumbSwapInv sign k = fun p : Ambient => KinkyPlumbing.signedSwap (sign k) p +
      (center (k,false), -KinkyPlumbing.planeTwist (sign k) (center (k,true))) := by
  funext p
  calc
    plumbSwapInv sign k p =
        ((KinkyPlumbing.planeTwist (sign k) p.2,KinkyPlumbing.planeTwist (sign k) p.1) : Ambient) +
          (center (k,false),-KinkyPlumbing.planeTwist (sign k) (center (k,true))) := by
      change (center (k,false) + KinkyPlumbing.planeTwist (sign k) p.2,
          KinkyPlumbing.planeTwist (sign k) (p.1-center (k,true))) = _
      apply Prod.ext
      · exact add_comm _ _
      · change KinkyPlumbing.planeTwist (sign k) (p.1-center (k,true)) =
          KinkyPlumbing.planeTwist (sign k) p.1 + -KinkyPlumbing.planeTwist (sign k) (center (k,true))
        rw [map_sub,sub_eq_add_neg]
    _ = _ := congrArg (fun q : Ambient =>
      q + (center (k,false),-KinkyPlumbing.planeTwist (sign k) (center (k,true))))
        (KinkyPlumbing.signedSwap_apply (sign k) p).symm

theorem hasFDerivAt_plumbSwap (sign : Fin n → Bool) (k : Fin n) (p : Ambient) :
    HasFDerivAt (plumbSwap sign k)
      (KinkyPlumbing.signedSwap (sign k)).toContinuousLinearMap p := by
  rw [plumbSwap_affine]
  exact (KinkyPlumbing.signedSwap (sign k)).toContinuousLinearMap.hasFDerivAt.add_const _

theorem hasFDerivAt_plumbSwapInv (sign : Fin n → Bool) (k : Fin n) (p : Ambient) :
    HasFDerivAt (plumbSwapInv sign k)
      (KinkyPlumbing.signedSwap (sign k)).toContinuousLinearMap p := by
  rw [plumbSwapInv_affine]
  exact (KinkyPlumbing.signedSwap (sign k)).toContinuousLinearMap.hasFDerivAt.add_const _

theorem det_fderiv_plumbSwap (sign : Fin n → Bool) (k : Fin n) (p : Ambient) :
    LinearMap.det (fderiv ℝ (plumbSwap sign k) p).toLinearMap = 1 := by
  rw [(hasFDerivAt_plumbSwap sign k p).fderiv]
  exact PlumbingPushOffLocalSigns.det_signedSwap (sign k)

theorem det_fderiv_plumbSwapInv (sign : Fin n → Bool) (k : Fin n) (p : Ambient) :
    LinearMap.det (fderiv ℝ (plumbSwapInv sign k) p).toLinearMap = 1 := by
  rw [(hasFDerivAt_plumbSwapInv sign k p).fderiv]
  exact PlumbingPushOffLocalSigns.det_signedSwap (sign k)

end Poincare4D.ActualBlockPositivePhysicalChanges
#print axioms Poincare4D.ActualBlockPositivePhysicalChanges.det_fderiv_plumbSwap
#print axioms Poincare4D.ActualBlockPositivePhysicalChanges.det_fderiv_plumbSwapInv
