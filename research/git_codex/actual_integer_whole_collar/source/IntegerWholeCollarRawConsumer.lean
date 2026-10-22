import IntegerWholeCollarMain

/-! Frozen native all-integer insertion target; no proof is asserted by this file.
All fitting witnesses may depend on m. The literal multiPatch, not old Bool patch, is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerWholeCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


open ActualIntegerGlobalInsertionSpec

/-- The literal expanded original Target, with no Target-as-input. -/
theorem integer_whole_collar_expanded_raw_consumer :
∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room U τ ε m V →
    multiInsertionLaws room U τ ε η m V D Vg →
    ∃ C : WholeCollar O T Q S a b A,
      C.map = (fun z => multiReplacement room τ ε η D m (planeCoordinates.symm z)) ∧
      (∀ z ∈ C.neighborhood, JFour.IsInteriorPoint (C.map z)) ∧
      (C.map =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] W.collar.map) ∧
      (C.map =ᶠ[𝓝 ((1 : ℝ), (0 : ℝ))] W.collar.map) := integerWholeCollarTarget_holds

/-- Fully expanded fitting AND insertion hypotheses from the genuine C2
integer API; beta, its native derivatives, entire germs and arbitrary m remain
literal. There is no supplied output collar or frame. -/
theorem integer_whole_collar_fully_expanded_laws_consumer :
∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    (0<ε ∧ IsOpen V ∧ rectangle⊆V ∧
  originalGermLaws room τ ε V ∧
  (∀ q∈V, affine τ ε (straightBaseline q)∈room.chart.source ∧
    affine τ ε (multiPatch m q)∈room.chart.source ∧
    nativeBaseline room τ ε q∈U ∧ multiNative room τ ε m q∈U) ∧
  (∀ q∈rectangle, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta ∧
    oldSource τ ε q∈interior B.K ∧
    oldSource τ ε q∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    oldSource τ ε q∈lens ∧ (0<q.2 → oldSource τ ε q∈interior lens))) →
    (let β := multiReplacement room τ ε η D m
  0<η ∧ IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
  Vg=multiPlateau η D ∧ IsOpen Vg ∧ rectangle⊆Vg ∧ Vg⊆V ∧
  ContDiff ℝ ∞ (sourceMap τ ε) ∧ ContDiff ℝ ∞ (inverseSource τ ε) ∧
  (∀ q, inverseSource τ ε (sourceMap τ ε q)=q) ∧
  (∀ z, sourceMap τ ε (inverseSource τ ε z)=z) ∧
  IsCompact (sourceMap τ ε '' sourceSupport η) ∧
  (∀ q∈D, affine τ ε (multiCut η m q)∈room.chart.source ∧
    room.chart (affine τ ε (multiCut η m q))∈U) ∧
  (∀ q∈D, planeCoordinates (sourceMap τ ε q)∈lens → 0≤q.2) ∧
  ContMDiff IPlane JFour ∞ β ∧
  (∀ z∈complexLens, Injective (mfderiv IPlane JFour β z)) ∧
  (∀ z∈complexLens, JFour.IsInteriorPoint (β z)) ∧
  (∀ z∈planeCoordinates ⁻¹' frontier lens, β z=B.beta z) ∧
  -- Global, not merely within-lens support control.
  (∀ z, z∉sourceMap τ ε '' sourceSupport η → β z=B.beta z) ∧
  -- Genuine ambient germs on ENTIRE unchanged physical complement, including all three gluing sides.
  (∀ z∈complexLens, z∉relativeStrip τ ε → β =ᶠ[𝓝 z] B.beta) ∧
  -- SAME original two corner germs, not just their point values.
  β =ᶠ[𝓝 (planeCoordinates.symm (0,0))] B.beta ∧
  β =ᶠ[𝓝 (planeCoordinates.symm (1,0))] B.beta ∧
  -- Uncut model equality on a TWO-DIMENSIONAL OPEN neighborhood of the whole rectangle.
  EqOn (fun q=>β (sourceMap τ ε q)) (multiNative room τ ε m) Vg ∧
  (∀ q∈Vg, β =ᶠ[𝓝 (sourceMap τ ε q)]
    (fun z=>multiNative room τ ε m (inverseSource τ ε z))) ∧
  (∀ q∈Vg, room.chart.symm (β (sourceMap τ ε q))=affine τ ε (multiPatch m q)) ∧
  -- Native derivative, with actual equality-dependent target-fiber transport.
  (∀ q∈Vg,
    mfderiv IPlane JFour β (sourceMap τ ε q)=
      (tangentSpaceCast JFour (multiNative room τ ε m q) (β (sourceMap τ ε q)) :
        TangentSpace JFour (multiNative room τ ε m q) →L[ℝ]
        TangentSpace JFour (β (sourceMap τ ε q))) ∘L
      ((mfderiv sourceModel JFour room.chart (affine τ ε (multiPatch m q))) ∘L
        ((fderiv ℝ (affine τ ε ∘ multiPatch m) q) ∘L
          fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)))) ∧
  -- Exact first-sheet incidence and finite literal added source; no unit-frequency tau substitution.
  (∀ q∈rectangle, β (sourceMap τ ε q)∈range (normalSlice O T a) ↔
    q.2=0 ∨ q∈addedSource m) ∧
  (sourceMap τ ε '' addedSource m).Finite ∧
  (m=0 → β=B.beta)) →
    ∃ C : WholeCollar O T Q S a b A,
      C.map = (fun z => multiReplacement room τ ε η D m (planeCoordinates.symm z)) ∧
      (∀ z ∈ C.neighborhood, JFour.IsInteriorPoint (C.map z)) ∧
      (C.map =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] W.collar.map) ∧
      (C.map =ᶠ[𝓝 ((1 : ℝ), (0 : ℝ))] W.collar.map) := integerWholeCollarTarget_holds

/-- The produced collar exposes its actual complete open regular boundary,
both original closed arc traces, all four sheet endpoints, and genuine
prescribed corner patches, in addition to the literal map and ambient germs. -/
theorem integer_whole_collar_full_boundary_consumer
    (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane)
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg) :
    ∃ C : WholeCollar O T Q S a b A,
      C.map=(fun z=>multiReplacement room τ ε η D m (planeCoordinates.symm z)) ∧
      IsOpen C.neighborhood ∧ frontier lens⊆C.neighborhood ∧
      ContMDiffOn WholeWhitneyCollar.planeModel JFour ∞ C.map C.neighborhood ∧
      (∀ z∈C.neighborhood,Injective (mfderiv WholeWhitneyCollar.planeModel JFour C.map z)) ∧
      (∀ z∈C.neighborhood,JFour.IsInteriorPoint (C.map z)) ∧
      (∀ t∈Icc (0:ℝ) 1,C.map (diam t)=A.arcs.leftExtension t) ∧
      (∀ t∈Icc (0:ℝ) 1,C.map (upper t)=A.arcs.rightExtension t) ∧
      C.map (diam 0)=normalSlice O T a A.u₀ ∧
      C.map (upper 0)=normalSlice Q S b A.v₀ ∧
      C.map (diam 1)=normalSlice O T a A.u₁ ∧
      C.map (upper 1)=normalSlice Q S b A.v₁ ∧
      AgreedCornerGerms O T Q S a b A C.neighborhood C.map ∧
      (C.map =ᶠ[𝓝 ((0:ℝ),(0:ℝ))] W.collar.map) ∧
      (C.map =ᶠ[𝓝 ((1:ℝ),(0:ℝ))] W.collar.map) := by
  obtain ⟨C,heq,hi,h0,h1⟩ := integerWholeCollarTarget_holds room U τ ε η m V D Vg hf hil
  refine ⟨C,heq,C.open_neighborhood,C.frontier_in,C.smooth,C.rank,hi,C.left,C.right,
    ?_,?_,?_,?_,C.corners,h0,h1⟩
  · exact (C.left 0 (by constructor <;> norm_num)).trans A.left_zero
  · exact (C.right 0 (by constructor <;> norm_num)).trans A.right_zero
  · exact (C.left 1 (by constructor <;> norm_num)).trans A.left_one
  · exact (C.right 1 (by constructor <;> norm_num)).trans A.right_one

end Poincare4D.ActualIntegerWholeCollar
