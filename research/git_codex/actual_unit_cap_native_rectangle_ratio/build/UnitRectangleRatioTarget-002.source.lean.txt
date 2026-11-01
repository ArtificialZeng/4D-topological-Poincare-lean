import UnitCapRectangleConsumer
import UnitNormalMatchingMain
import UnitTransitionJoint
import BaselineGeometry
import LoopRatioTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates
open ActualOriginalSameCapBoundaryFrame ActualNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualIntegerFramingObstruction ActualUnitCapRelativeNormalMatching
abbrev NativeRect := ActualUnitCapNativeRectangleCoordinates.Rect
abbrev RectFront := frontier ClosedBoundaryTwistPatch.rectangle

theorem nativeRectangle_closed : IsClosed ClosedBoundaryTwistPatch.rectangle := isClosed_Icc.prod isClosed_Icc

def frontRect (p : RectFront) : NativeRect := ⟨p.val,nativeRectangle_closed.frontier_subset p.property⟩

theorem bottom_mem_frontier (u : Arc) : ((u : ℝ),(0 : ℝ))∈frontier ClosedBoundaryTwistPatch.rectangle := by
  refine ⟨subset_closure (bottom_rectangle u),?_⟩
  intro hi
  change ((u : ℝ),(0 : ℝ))∈interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) at hi
  rw [interior_prod_eq,interior_Icc,interior_Icc] at hi
  exact (lt_irrefl (0 : ℝ)) hi.2.1

def bottomFront (u : Arc) : RectFront := ⟨((u : ℝ),0),bottom_mem_frontier u⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def oldPoint (L : UnitCapIntegerInsertionData E m caller) (q : NativeRect) : ActualUnitPolarTwistPatch.Four :=
  centeredScale L.P.epsilon (ClosedBoundaryTwistPatch.straightBaseline q.val)

theorem oldBaseEq (L : UnitCapIntegerInsertionData E m caller) (q : NativeRect) :
    E.chart (oldPoint L q)=cap (rectSource L q) :=
  (L.baseline q.val (L.rectangle_in q.property)).trans (congrArg cap (L.source_formula q.val))

/-- Actual OLD and NEW readings, not model values assigned to physical classes.
The old global frame is retained; orientation and winding success are not inputs. -/
structure UnitRectangleRatioData
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (R : UnitCapRectangleCoordinatesData L Sec) where
  oldA : ∀ q : NativeRect,ActualUnitPolarTwistPatch.Four ≃L[ℝ] TangentSpace JFour (cap (rectSource L q))
  oldA_actual : ∀ (q : NativeRect) (v : ActualUnitPolarTwistPatch.Four),oldA q v=
    tangentTransport (oldBaseEq L q)
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (oldPoint L q) v)
  old_class_nonzero : ∀ q : NativeRect,
    (Submodule.Quotient.mk (oldA q ClosedBoundaryTwistPatch.e1) : DiskNormalQuotient cap (rectSource L q))≠0
  gOld : C(NativeRect,Punctured)
  old_value : ∀ q : NativeRect,(gOld q).val=
    (globalTrivialization Dold.coordinates
      ⟨⟨rectDisk L q,Dold.coordinates.room.contains (rectDisk L q).property⟩,
        (Submodule.Quotient.mk (oldA q ClosedBoundaryTwistPatch.e1) : DiskNormalQuotient cap (rectSource L q))⟩).2
  gNew : C(NativeRect,ℂ)
  new_value : ∀ q : NativeRect,gNew q=
    (Match.integer.diskCoordinates
      ⟨rectDisk L q,Submodule.Quotient.mk (R.A q ClosedBoundaryTwistPatch.e1)⟩).2
  T : NativeRect → ℂ ≃L[ℝ] ℂ
  T_value : ∀ (q : NativeRect) (w : ℂ),T q w=
    (Match.integer.diskCoordinates ⟨rectDisk L q,(R.Q q).symm w⟩).2
  T_joint : Continuous (fun p : NativeRect × ℂ=>T p.1 p.2)
  T_native : ∀ (q : NativeRect) (v : ActualUnitPolarTwistPatch.Four),
    T q (ActualIntegerFrequencyQuotient.multiReading m q.val v)=
      (Match.integer.diskCoordinates ⟨rectDisk L q,Submodule.Quotient.mk (R.A q v)⟩).2
  new_transition_reading : ∀ q : NativeRect,gNew q=T q (ActualIntegerFrequencyQuotient.multiReading m q.val ClosedBoundaryTwistPatch.e1)
  old_bottom : ∀ u : Arc,(gOld (bottomRect u)).val=(Dold.loop (bottomTheta L u)).val
  new_bottom : ∀ u : Arc,gNew (bottomRect u)=(Match.integer.loop (bottomTheta L u)).val
  side_values : ∀ q : NativeRect,threeSides q → gNew q=(gOld q).val
  frontier_nonzero : ∀ p : RectFront,gNew (frontRect p)≠0
  rho : C(RectFront,Punctured)
  rho_value : ∀ p : RectFront,(rho p).val=gNew (frontRect p)/(gOld (frontRect p)).val
  three_sides_one : ∀ p : RectFront,threeSides (frontRect p) → rho p=⟨1,one_ne_zero⟩
  bottom_ratio : ∀ u : Arc,rho (bottomFront u)=
    ActualLoopRatioWinding.loopQuotient Match.integer.loop Dold.loop (bottomTheta L u)

def unitRectangleRatioChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (R : UnitCapRectangleCoordinatesData L Sec),Nonempty (UnitRectangleRatioData M Dold L Sec Match R)

def unitRectangleRatioPrimitiveTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z))
    (_oldHint : ∀ z∈disk,JFour.IsInteriorPoint (cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (_hU : ∀ x∈U,JFour.IsInteriorPoint x)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma),
    0<caller → 0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    ∃ (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
      (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
      (R : UnitCapRectangleCoordinatesData L Sec),Nonempty (UnitRectangleRatioData M Dold L Sec Match R)
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioChosenTarget
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioPrimitiveTarget
