import UnitCapSectionConsumer
import FrequencyBottomReading

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualOriginalSameCapBoundaryFrame
open ActualWhitneyBoundaryFraming ActualNormalQuotientBundle ActualIntegerFrequencyQuotient
abbrev Arc := Icc (0 : ℝ) 1

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def bottomSource (L : UnitCapIntegerInsertionData E m caller) (u : Arc) : ℂ :=
  unitSource theta0 L.P.epsilon ((u : ℝ),0)

def bottomPoint (L : UnitCapIntegerInsertionData E m caller) (u : Arc) : ActualUnitPolarTwistPatch.Four :=
  centeredScale L.P.epsilon (ActualIntegerFrequencyTwistPatch.multiPatch m ((u : ℝ),0))

lemma bottom_rectangle (u : Arc) : ((u : ℝ),(0 : ℝ))∈ClosedBoundaryTwistPatch.rectangle :=
  ⟨u.property,by norm_num⟩

def bottomDisk (L : UnitCapIntegerInsertionData E m caller) (u : Arc) : disk :=
  ⟨bottomSource L u,L.P.source_in_disk _ (bottom_rectangle u)⟩

def bottomTheta (L : UnitCapIntegerInsertionData E m caller) (u : Arc) : Circle :=
  ⟨bottomSource L u,(L.P.source_boundary _ (bottom_rectangle u)).mpr rfl⟩

/-- ACTUAL physical equality supplied by the SAME L.rectangle_formula. -/
theorem bottomBaseEq (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    E.chart (bottomPoint L u)=L.capNew (bottomSource L u) :=
  (L.rectangle_formula _ (bottom_rectangle u)).symm

/-- Coordinates on the real quotient, not a model reading substituted for a
native class. The total-space topology is the existing coinduced NormalTotal. -/
structure UnitCapBottomCoordinatesData (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) where
  A : ∀ u : Arc,ActualUnitPolarTwistPatch.Four ≃L[ℝ] TangentSpace JFour (L.capNew (bottomSource L u))
  A_actual : ∀ (u : Arc) (v : ActualUnitPolarTwistPatch.Four),
    A u v=tangentTransport (bottomBaseEq L u)
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (bottomPoint L u) v)
  A_inverse_actual : ∀ (u : Arc) (v : TangentSpace JFour (L.capNew (bottomSource L u))),
    (A u).symm v=mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm
      (L.capNew (bottomSource L u)) v
  Q : ∀ u : Arc,DiskNormalQuotient L.capNew (bottomSource L u) ≃ₗ[ℝ] ℂ
  Q_mk : ∀ (u : Arc) (v : TangentSpace JFour (L.capNew (bottomSource L u))),
    Q u (Submodule.Quotient.mk v)=multiReading m ((u : ℝ),0) ((A u).symm v)
  Q_symm : ∀ (u : Arc) (w : ℂ),
    (Q u).symm w=Submodule.Quotient.mk (A u (multiRightInverse m ((u : ℝ),0) w))
  prescribed_reading : ∀ u : Arc,Q u (Sec.sigma.value (bottomTheta L u))=bottomReading m (u : ℝ)
  inverse_joint : Continuous (fun p : Arc × ℂ=>
    (⟨bottomDisk L p.1,(Q p.1).symm p.2⟩ : NormalTotal L.capNew disk))
  forward_sections : ∀ tau : ∀ u : Arc,DiskNormalQuotient L.capNew (bottomSource L u),
    Continuous (fun u : Arc=>(⟨bottomDisk L u,tau u⟩ : NormalTotal L.capNew disk)) →
    Continuous (fun u : Arc=>Q u (tau u))

/-- Strong SAME-L/Sec factory. No successful quotient coordinate data input. -/
def unitCapBottomChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L),
    Nonempty (UnitCapBottomCoordinatesData L Sec)

/-- Primitive-only actual insertion+section consumer. SAME E and original
collar inputs; L/Sec/native coordinates are internally supplied outputs. -/
def unitCapBottomInsertionTarget : Prop :=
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
      Nonempty (UnitCapBottomCoordinatesData L Sec)
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomChosenTarget
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomInsertionTarget
