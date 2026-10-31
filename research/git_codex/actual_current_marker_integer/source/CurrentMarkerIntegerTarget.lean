import RoundMarkerMain
import ReflectedLoopIntegerMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurrentMarkerInteger
open Set Function Metric Topology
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
open ActualRoundMarkerPullback ActualReflectedLoopInteger
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming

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
  {Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc}
  {hr : 0<rCut} {M : MarkedBoundaryFrame cap c β}
  {D : NormalizedMarkedComparison cap P G c β M}

/-- The literal current physical model-source marker, with only its nonzero
unit value packaged in the punctured plane. No proxy loop or cut is selected. -/
def actualSourceLoop (K : RoundMarkerPullbackData Q hr D) : C(Circle,Punctured) where
  toFun u := ⟨(K.source_direction u).val,(K.source_direction u).coe_ne_zero⟩
  continuous_toFun :=
    (continuous_subtype_val.comp K.source_direction.continuous).subtype_mk _

/-- Every field refers to the SAME supplied physical K, Q and marked comparison.
The literal reflection and extension equivalence are outputs, not assumptions. -/
structure CurrentMarkerIntegerData (K : RoundMarkerPullbackData Q hr D) where
  literal_reflected : actualSourceLoop K=reflectedNormalizedLoop D.reading
  integer : IntegerLoopData (actualSourceLoop K)
  value_eq : integer.value=D.integer.value
  extension_iff : HasNonzeroExtension M.sigma ↔ integer.value=0
  canonical : integerWinding (actualSourceLoop K)=D.integer.value

def currentMarkerIntegerTarget : Prop :=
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
    (hr : 0<rCut) (M : MarkedBoundaryFrame cap c β)
    (D : NormalizedMarkedComparison cap P G c β M)
    (K : RoundMarkerPullbackData Q hr D), Nonempty (CurrentMarkerIntegerData K)

end Poincare4D.ActualCurrentMarkerInteger
