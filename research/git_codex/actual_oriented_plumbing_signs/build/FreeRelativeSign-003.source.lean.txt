import FreePullbackOrientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open DifferentialGeometry.Topology.Manifold

theorem relative_det_pos (A B : Ambient ≃L[ℝ] EFour)
    (o : Orientation ℝ EFour (Fin (Module.finrank ℝ EFour)))
    (h : tangentOrientationEquiv A.symm.toLinearEquiv o =
      tangentOrientationEquiv B.symm.toLinearEquiv o) :
    0 < LinearMap.det (A.trans B.symm).toLinearEquiv.toLinearMap := by
  let os := tangentOrientationEquiv A.symm.toLinearEquiv o
  have hm : Orientation.map (Fin (Module.finrank ℝ Ambient))
      (A.trans B.symm).toLinearEquiv os = os := by
    rw [← tangentOrientationEquiv_self]
    change tangentOrientationEquiv (A.toLinearEquiv.trans B.symm.toLinearEquiv) os = os
    rw [tangentOrientationEquiv_trans]
    change tangentOrientationEquiv B.symm.toLinearEquiv
      (tangentOrientationEquiv (A.symm.toLinearEquiv).symm
        (tangentOrientationEquiv A.symm.toLinearEquiv o)) = os
    rw [tangentOrientationEquiv_symm A.symm.toLinearEquiv]
    exact h.symm
  exact (Orientation.map_eq_iff_det_pos os (A.trans B.symm).toLinearEquiv (by simp)).mp hm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

theorem free_relative_det_pos [PreconnectedSpace S] (F : FreeImmersion d S)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (x y : S)
    (hxy : d x.val = d y.val) :
    0 < LinearMap.det ((freeDerivative F (freeZeroPoint F x)).trans
      (freeDerivative F (freeZeroPoint F y)).symm).toLinearEquiv.toLinearMap := by
  have hs := freePullback_zero_eq F oX x y
  have himg : F.H (freeZeroPoint F x).val = F.H (freeZeroPoint F y).val :=
    (F.zero x.val (F.source_sub x.property)).trans
      (hxy.trans (F.zero y.val (F.source_sub y.property)).symm)
  change tangentOrientationEquiv (freeDerivative F (freeZeroPoint F x)).symm.toLinearEquiv
      ((ambientSmoothOrientation oX).val (F.H (freeZeroPoint F x).val)) =
    tangentOrientationEquiv (freeDerivative F (freeZeroPoint F y)).symm.toLinearEquiv
      ((ambientSmoothOrientation oX).val (F.H (freeZeroPoint F y).val)) at hs
  rw [← himg] at hs
  exact relative_det_pos _ _ _ hs
end Poincare4D.ActualOrientedPlumbingSigns
