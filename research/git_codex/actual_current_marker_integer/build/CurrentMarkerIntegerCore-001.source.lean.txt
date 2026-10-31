import CurrentMarkerIntegerTarget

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
  (K : RoundMarkerPullbackData Q hr D)

/-- Pointwise equality of the ACTUAL source marker and literal double
conjugation. The real scalar normalization is the same complex division. -/
theorem sourceLoop_literal_reflected :
    actualSourceLoop K=reflectedNormalizedLoop D.reading := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  change (K.source_direction u).val=
    star (normalizedValue (D.reading (conjugateCircle u)))
  rw [K.source_direction_value,K.direction_value]
  congr 1
  simp [normalizedValue,RCLike.real_smul_eq_coe_mul,div_eq_mul_inv,mul_comm]

/-- The canonical integer of this SAME current marker, from the actual
double-conjugation lift theorem and original reading package. -/
theorem sourceLoop_integerWinding :
    integerWinding (actualSourceLoop K)=D.integer.value := by
  rw [sourceLoop_literal_reflected K,integerWinding_reflected]
  exact (loopData_value_eq_integerWinding D.reading D.integer).symm

theorem sourceLoop_value (E : IntegerLoopData (actualSourceLoop K)) :
    E.value=D.integer.value :=
  (loopData_value_eq_integerWinding _ E).trans (sourceLoop_integerWinding K)

/-- A genuine integer package is produced for the literal physical marker.
The independent marked-section extension iff is transferred by the proved
integer equality; its obstruction is not assumed to vanish. -/
theorem currentMarkerInteger_of_actual : Nonempty (CurrentMarkerIntegerData K) := by
  obtain ⟨E⟩ := integerLoopTarget_holds (actualSourceLoop K)
  have hv := sourceLoop_value K E
  exact ⟨{
    literal_reflected := sourceLoop_literal_reflected K
    integer := E
    value_eq := hv
    extension_iff := by
      rw [hv]
      exact D.extension_iff
    canonical := sourceLoop_integerWinding K }⟩

end Poincare4D.ActualCurrentMarkerInteger
#print axioms Poincare4D.ActualCurrentMarkerInteger.sourceLoop_literal_reflected
#print axioms Poincare4D.ActualCurrentMarkerInteger.sourceLoop_integerWinding
#print axioms Poincare4D.ActualCurrentMarkerInteger.currentMarkerInteger_of_actual
