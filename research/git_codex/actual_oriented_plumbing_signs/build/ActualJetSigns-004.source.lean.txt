import FreeRelativeSign
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing ActualDoublePointNormalForm ActualImmersionNormalFrame
open DifferentialGeometry.Topology.Manifold
local instance : ChartedSpace Ambient Ambient := chartedSpaceSelf Ambient
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

theorem actual_jet_sign_product [PreconnectedSpace S]
    (P : IsolatedDoublePointPacket d S) (J : PlumbingJetData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (i : P.representatives) :
    0 < normalDet (J.left i).change * normalDet (J.right i).change := by
  let x : S := ⟨i.val.val.1,i.val.property.1⟩
  let y : S := ⟨i.val.val.2,i.val.property.2.1⟩
  have hp : d x.val = d y.val := i.val.property.2.2.2
  let C := P.normal_form i
  have hs : d x.val ∈ C.chart.source := by
    simpa only [add_zero] using C.left_mem 0 (mem_ball_self C.radius_pos)
  let D : EFour ≃L[ℝ] Ambient := (chartMDifferentiable C.chart).mfderiv hs
  let Bx := freeDerivative J.free (freeZeroPoint J.free x)
  let By := freeDerivative J.free (freeZeroPoint J.free y)
  let swap : Ambient ≃L[ℝ] Ambient := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hswap : mfderiv JFour ICoord (swappedChart C.chart) (d y.val) =
      swap.toContinuousLinearMap.comp D.toContinuousLinearMap := by
    rw [← hp]
    change mfderiv JFour ICoord (swap ∘ C.chart) (d x.val) = _
    rw [mfderiv_comp _ (show MDifferentiableAt ICoord ICoord swap _ from swap.mdifferentiableAt)
      (C.chart.mdifferentiableAt (by simp) hs)]
    rw [swap.mfderiv_eq]
    rfl
  have hj := both_actual_chart_jets P J i
  have hL := hj.1
  have hR := hj.2
  unfold IPlane at hL hR
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hL hR
  have eL : (J.left i).change.Lambda = Bx.trans D := by
    apply ContinuousLinearEquiv.ext
    funext v
    have hv := congrArg (fun A : Ambient →L[ℝ] Ambient => A v) hL
    change D ((mfderiv ICoord JFour J.free.H (x.val,0)) v) = (J.left i).change.Lambda v at hv
    change (J.left i).change.Lambda v = D (freeDerivative J.free (freeZeroPoint J.free x) v)
    rw [freeDerivative_apply]
    exact hv.symm
  have eR : (J.right i).change.Lambda = (By.trans D).trans swap := by
    apply ContinuousLinearEquiv.ext
    funext v
    have hv := congrArg (fun A : Ambient →L[ℝ] Ambient => A v) hR
    change (mfderiv JFour ICoord (swappedChart C.chart) (d y.val))
      ((mfderiv ICoord JFour J.free.H (y.val,0)) v) = (J.right i).change.Lambda v at hv
    rw [hswap] at hv
    change (J.right i).change.Lambda v = swap (D (freeDerivative J.free (freeZeroPoint J.free y) v))
    rw [freeDerivative_apply]
    exact hv.symm
  have eT : plumbingTransition (J.left i).change (J.right i).change = Bx.trans By.symm := by
    apply ContinuousLinearEquiv.ext
    funext v
    apply (J.right i).change.Lambda.injective
    change (J.right i).change.Lambda
      ((J.right i).change.Lambda.symm (swap ((J.left i).change.Lambda v))) =
      (J.right i).change.Lambda (By.symm (Bx v))
    rw [ContinuousLinearEquiv.apply_symm_apply,eL,eR]
    change swap (D (Bx v)) = swap (D (By (By.symm (Bx v))))
    rw [By.apply_symm_apply]
  have hpos := free_relative_det_pos J.free oX x y hp
  rw [← eT] at hpos
  let T := plumbingTransition (J.left i).change (J.right i).change
  have hcomp : (J.right i).change.Lambda.toLinearMap.comp T.toLinearMap =
      swap.toLinearMap.comp (J.left i).change.Lambda.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact (J.right i).change.Lambda.apply_symm_apply _
  have hmul : LinearMap.det T.toLinearMap * normalDet (J.right i).change =
      normalDet (J.left i).change := by
    rw [← det_triangular (J.right i).change,mul_comm,← LinearMap.det_comp,hcomp,
      LinearMap.det_comp,PlumbingPushOffLocalSigns.det_planeSwap,one_mul,
      det_triangular (J.left i).change]
  calc
    0 < LinearMap.det T.toLinearMap *
        (normalDet (J.right i).change * normalDet (J.right i).change) :=
      mul_pos hpos (mul_self_pos.mpr (normal_det_ne_zero (J.right i).change))
    _ = normalDet (J.left i).change * normalDet (J.right i).change := by
      rw [← hmul]; ring

theorem actualOrientedPlumbingSignsTarget_holds : actualOrientedPlumbingSignsTarget := by
  intro X _ _ _ _ d S _ P G oX i
  exact actual_jet_sign_product P G.jets oX i
end Poincare4D.ActualOrientedPlumbingSigns
