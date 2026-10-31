import ProtectedRoundWholeCutMain
import SameGNormalInverseMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundMarkerPullback
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualUnitCapWholeOuterMark ActualOriginalFiniteSourceFootNormalization
open ActualRealizedPlumbingCut ActualWholeFiniteCutComparison ActualPlumbingCutPresentation
open ActualProtectedMarkedWholeCut ActualSameGMarkedRadialGauge
open ActualContinuousNormalDiskRounding ActualProtectedRoundMarkedWholeCut
open ActualSameGNormalInverseComparison

def conjugateCircle (theta : Circle) : Circle :=
  ⟨star theta.val, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_star]
    exact mem_sphere_zero_iff_norm.mp theta.property⟩

def unitNormalPoint (r : ℝ) (hr : 0 < r) : closedBall (0:ℂ) (r/2) :=
  ⟨(r/2) • (1:ℂ), by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (half_pos hr).le,norm_one,mul_one]⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  {Dov : SameGMarkedOverlap cap g C P G c β a S R U}
  {B : ProtectedAmbientCollar Dov} {W : SameGMarkedRadialGauge Dov}
  {n : ℕ} {κ : P.representatives ≃ Fin n} {sign : Fin n → Bool}
  {aCut rCut : ℝ} {haCut : CutRadius G aCut} {Rc : RealizedCut G aCut rCut haCut}

def pulledOuter
    (Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)
    (p : Circle × closedBall (0:ℂ) (rCut/2)) : FiniteKinkPorts.OuterTorus n :=
  reflectedStandardOuter n Q.χ Q.normal_radius (Q.parameter.symm p).1 (Q.parameter.symm p).2

/-- Actual current cut and its literal parameter inverse, not a newly chosen family.
The two conjugations in the standard-model source marker are retained. -/
structure RoundMarkerPullbackData
    (Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)
    (hr : 0 < rCut) {M : MarkedBoundaryFrame cap c β}
    (D : NormalizedMarkedComparison cap P G c β M) where
  inverse_base : ∀ p,(Q.parameter.symm p).1=p.1
  inverse_normal : ∀ p,((Q.parameter.symm p).2:ℂ)=
    radialRound (circleNormalBlock Dov p.1) p.2.val
  physical : ∀ p,combinedAmbient B W 1
    (realizedMap Rc Q.comparison.equiv (FiniteKinkPlumbing.outerMark sign (pulledOuter Q p)))=
      markedBoundaryPhysical c β (p.1.val,p.2.val)
  direction : C(Circle,Circle)
  direction_value : ∀ theta,(direction theta).val=
    (1/‖(D.reading theta).val‖) • (D.reading theta).val
  unit_pullback : ∀ theta,((Q.parameter.symm (theta,unitNormalPoint rCut hr)).2:ℂ)=
    (rCut/2) • (direction theta).val
  model_base : ∀ theta,((pulledOuter Q (theta,unitNormalPoint rCut hr)).1:ℂ)=
    FiniteKinkPorts.outerRadius n • star theta.val
  model_normal : ∀ theta,((pulledOuter Q (theta,unitNormalPoint rCut hr)).2:ℂ)=
    GlobalSelfPlumbing.normalRadius • star (direction theta).val
  source_direction : C(Circle,Circle)
  source_direction_value : ∀ phi,(source_direction phi).val=
    star (direction (conjugateCircle phi)).val
  source_model_base : ∀ phi,
    ((pulledOuter Q (conjugateCircle phi,unitNormalPoint rCut hr)).1:ℂ)=
      FiniteKinkPorts.outerRadius n • phi.val
  source_model_normal : ∀ phi,
    ((pulledOuter Q (conjugateCircle phi,unitNormalPoint rCut hr)).2:ℂ)=
      GlobalSelfPlumbing.normalRadius • (source_direction phi).val

def roundMarkerPullbackTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool)
    (aCut rCut : ℝ) (haCut : CutRadius G aCut) (Rc : RealizedCut G aCut rCut haCut)
    (Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)
    (hr : 0 < rCut) (M : MarkedBoundaryFrame cap c β)
    (D : NormalizedMarkedComparison cap P G c β M),Nonempty (RoundMarkerPullbackData Q hr D)

end Poincare4D.ActualRoundMarkerPullback
#print axioms Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget
