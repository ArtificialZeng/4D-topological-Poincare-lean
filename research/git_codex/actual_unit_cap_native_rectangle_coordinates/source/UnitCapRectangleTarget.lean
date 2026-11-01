import UnitCapBottomConsumer
import UnitComplementTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualUnitCapNativeBottomCoordinates
open ActualOriginalSameCapBoundaryFrame ActualNormalQuotientBundle ActualIntegerFrequencyQuotient
abbrev Rect := ClosedBoundaryTwistPatch.rectangle

def bottomRect (u : Arc) : Rect := ⟨((u : ℝ),0),bottom_rectangle u⟩
def threeSides (q : Rect) : Prop := q.val.1=0 ∨ q.val.1=1 ∨ q.val.2=2

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def rectSource (L : UnitCapIntegerInsertionData E m caller) (q : Rect) : ℂ :=
  unitSource theta0 L.P.epsilon q.val

def rectPoint (L : UnitCapIntegerInsertionData E m caller) (q : Rect) : ActualUnitPolarTwistPatch.Four :=
  centeredScale L.P.epsilon (ActualIntegerFrequencyTwistPatch.multiPatch m q.val)

def rectDisk (L : UnitCapIntegerInsertionData E m caller) (q : Rect) : disk :=
  ⟨rectSource L q,L.P.source_in_disk q.val q.property⟩

theorem rectBaseEq (L : UnitCapIntegerInsertionData E m caller) (q : Rect) :
    E.chart (rectPoint L q)=L.capNew (rectSource L q) := (L.rectangle_formula q.val q.property).symm

/-- Native coordinates of the WHOLE actual rectangle with exact old-side
geometry; no transition winding, free frame, new topology or integer success. -/
structure UnitCapRectangleCoordinatesData (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) where
  A : ∀ q : Rect,ActualUnitPolarTwistPatch.Four ≃L[ℝ] TangentSpace JFour (L.capNew (rectSource L q))
  A_actual : ∀ (q : Rect) (v : ActualUnitPolarTwistPatch.Four),A q v=
    tangentTransport (rectBaseEq L q)
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (rectPoint L q) v)
  A_inverse_actual : ∀ (q : Rect) (v : TangentSpace JFour (L.capNew (rectSource L q))),
    (A q).symm v=mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (rectSource L q)) v
  Q : ∀ q : Rect,DiskNormalQuotient L.capNew (rectSource L q) ≃ₗ[ℝ] ℂ
  Q_mk : ∀ (q : Rect) (v : TangentSpace JFour (L.capNew (rectSource L q))),
    Q q (Submodule.Quotient.mk v)=multiReading m q.val ((A q).symm v)
  Q_symm : ∀ (q : Rect) (w : ℂ),(Q q).symm w=
    Submodule.Quotient.mk (A q (multiRightInverse m q.val w))
  inverse_joint : Continuous (fun p : Rect × ℂ=>
    (⟨rectDisk L p.1,(Q p.1).symm p.2⟩ : NormalTotal L.capNew disk))
  forward_sections : ∀ tau : ∀ q : Rect,DiskNormalQuotient L.capNew (rectSource L q),
    Continuous (fun q : Rect=>(⟨rectDisk L q,tau q⟩ : NormalTotal L.capNew disk)) →
    Continuous (fun q : Rect=>Q q (tau q))
  A_bottom_compat : ∀ (Bot : UnitCapBottomCoordinatesData L Sec) (u : Arc),A (bottomRect u)=Bot.A u
  Q_bottom_compat : ∀ (Bot : UnitCapBottomCoordinatesData L Sec) (u : Arc),Q (bottomRect u)=Bot.Q u
  prescribed_bottom : ∀ u : Arc,Q (bottomRect u) (Sec.sigma.value (bottomTheta L u))=bottomReading m (u : ℝ)
  side_outside : ∀ q : Rect,threeSides q →
    rectSource L q∉L.sourceChart '' ActualUnitSourceComplementRetraction.patchInterior
  side_germ : ∀ q : Rect,threeSides q →L.capNew=ᶠ[𝓝 (rectSource L q)] cap
  side_value : ∀ q : Rect,threeSides q →L.capNew (rectSource L q)=cap (rectSource L q)
  side_model_germ : ∀ q : Rect,threeSides q →
    ActualIntegerFrequencyTwistPatch.multiPatch m=ᶠ[𝓝 q.val] ActualIntegerFrequencyTwistPatch.multiPatch 0
  side_model_reading : ∀ q : Rect,threeSides q →multiReading m q.val=multiReading 0 q.val

def unitCapRectangleChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L),
    Nonempty (UnitCapRectangleCoordinatesData L Sec)

def unitCapRectangleInsertionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ),
    0<caller → 0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    ∃ (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L),
      Nonempty (UnitCapRectangleCoordinatesData L Sec)
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleChosenTarget
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleInsertionTarget
