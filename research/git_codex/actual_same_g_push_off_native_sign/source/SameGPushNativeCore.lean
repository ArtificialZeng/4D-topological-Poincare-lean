import SameGPushNativeFreeDifferential
import SameGPushNativePushDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  (G : CompatiblePlumbingData cap unitDisk P)

theorem native_normal_read_mk (z : ℂ) (hz : z∈unitDisk)
    (v : EuclideanSpace ℝ (Fin 4)) :
    actualNormalRead G z hz (Submodule.Quotient.mk v)=
      ((actualFreeJet G z hz).val.symm v).2 := by
  exact trueNormalQuotientEquiv_mk
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap z)
    (show Ambient ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from (actualFreeJet G z hz).val)
    (actualFreeJet G z hz).property.2 v

/-- The left push really meets the RIGHT original sheet; the actual quotient
operator at that shifted right source is its RIGHT inverse normal block. -/
theorem native_left_operator (hfree : G.jets.free.H=G.H)
    (i : P.representatives) (δ : ℂ) (hδ : NativePushBounds G i δ) :
    leftNativeOperator G i δ (native_left_mem G i δ hδ) (native_left_eq G i δ hδ)=
      (G.jets.right i).change.B.symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  change actualNormalRead G (leftBase G i δ) (native_left_mem G i δ hδ)
    (Submodule.Quotient.mk (tangentTransport (native_left_eq G i δ hδ)
      (mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ) v)))=_
  rw [native_normal_read_mk]
  let E : Ambient ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (actualFreeJet G (leftBase G i δ) (native_left_mem G i δ hδ)).val
  let b : EuclideanSpace ℝ (Fin 4) := tangentTransport (native_left_eq G i δ hδ)
    (mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ) v)
  let q : Ambient := E.symm b
  change q.2=(G.jets.right i).change.B.symm v
  have he := native_right_free_chart G i hfree ((G.jets.left i).change.B δ)
    hδ.left_other (native_left_mem G i δ hδ) q
  change (mfderiv JFour ICoord (P.normal_form i).chart (cap (leftBase G i δ)))
    (E q)=(((G.jets.right i).change.Lambda q).2,
      ((G.jets.right i).change.Lambda q).1) at he
  have hE : E q=b := E.apply_symm_apply b
  rw [hE] at he
  have hp := native_left_push_chart G i δ hδ v
  change (mfderiv JFour ICoord (P.normal_form i).chart (cap (leftBase G i δ))) b=(v,0) at hp
  rw [hp] at he
  have hcoord := congrArg Prod.fst he
  change v=((G.jets.right i).change.Lambda (q.1,q.2)).2 at hcoord
  rw [(G.jets.right i).change.formula] at hcoord
  apply (G.jets.right i).change.B.injective
  exact hcoord.symm.trans ((G.jets.right i).change.B.apply_symm_apply v).symm

/-- The right push meets the LEFT original sheet; all tangent transport and
normal coordinates are those of the same actual G. -/
theorem native_right_operator (hfree : G.jets.free.H=G.H)
    (i : P.representatives) (δ : ℂ) (hδ : NativePushBounds G i δ) :
    rightNativeOperator G i δ (native_right_mem G i δ hδ) (native_right_eq G i δ hδ)=
      (G.jets.left i).change.B.symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  change actualNormalRead G (rightBase G i δ) (native_right_mem G i δ hδ)
    (Submodule.Quotient.mk (tangentTransport (native_right_eq G i δ hδ)
      (mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ) v)))=_
  rw [native_normal_read_mk]
  let E : Ambient ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (actualFreeJet G (rightBase G i δ) (native_right_mem G i δ hδ)).val
  let b : EuclideanSpace ℝ (Fin 4) := tangentTransport (native_right_eq G i δ hδ)
    (mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ) v)
  let q : Ambient := E.symm b
  change q.2=(G.jets.left i).change.B.symm v
  have he := native_left_free_chart G i hfree ((G.jets.right i).change.B δ)
    hδ.right_other (native_right_mem G i δ hδ) q
  change (mfderiv JFour ICoord (P.normal_form i).chart (cap (rightBase G i δ)))
    (E q)=(G.jets.left i).change.Lambda q at he
  have hE : E q=b := E.apply_symm_apply b
  rw [hE] at he
  have hp := native_right_push_chart G i δ hδ v
  change (mfderiv JFour ICoord (P.normal_form i).chart (cap (rightBase G i δ))) b=(0,v) at hp
  rw [hp] at he
  have hcoord := congrArg Prod.snd he
  change v=((G.jets.left i).change.Lambda (q.1,q.2)).2 at hcoord
  rw [(G.jets.left i).change.formula] at hcoord
  apply (G.jets.left i).change.B.injective
  exact hcoord.symm.trans ((G.jets.left i).change.B.apply_symm_apply v).symm

theorem sameGPushNativeOperatorTarget_holds : sameGPushNativeOperatorTarget := by
  intro X _ _ _ _ cap _hd P G hfree i δ hδ
  exact ⟨{
    left_mem := native_left_mem G i δ hδ
    right_mem := native_right_mem G i δ hδ
    left_eq := native_left_eq G i δ hδ
    right_eq := native_right_eq G i δ hδ
    left_operator := native_left_operator G hfree i δ hδ
    right_operator := native_right_operator G hfree i δ hδ }⟩

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeOperatorTarget_holds
