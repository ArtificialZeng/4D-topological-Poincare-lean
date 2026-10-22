import NativeSignedLedgerFinal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerSignedCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull
open ActualNativeTwistFitting ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualIntegerGlobalInsertionSpec ActualIntegerGlobalInsertion
open ActualIntegerLedgerNextSpec ActualIntegerPostInsertionLedger
open ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)}
  {N : Set ActualBoundaryTwistStrip.Plane} {B : ProtectedGenericDisk W.collar F N}


/-- Fully expanded literal original native data and conclusion. -/
theorem exact_raw_native_signed_integer_sheet_crossings :
  ∀ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room Ui τ ε m V →
    multiInsertionLaws room Ui τ ε η m V D Vg →
    let β := multiReplacement room τ ε η D m
    NativeIntegerOriginalSheetCrossings room τ ε m β ∧
    InjOn (actualAddedPair room τ ε) (addedSource m) ∧
    ∀ q ∈ addedSource m,
      β (actualAddedPair room τ ε q).1 ∈ O ∧
      normalSlice O T a (actualAddedPair room τ ε q).2 =
        β (actualAddedPair room τ ε q).1 ∧
      ambientNormal O T (β (sourceMap τ ε q)) = a.val ∧
      (∀ w : ActualBoundaryTwistStrip.Plane,
        nativeNormalReading O T β (sourceMap τ ε q)
          (fderiv ℝ (sourceMap τ ε) q w) =
          (ε * (-Real.pi * (m:ℝ) * deriv flatTime q.1 * w.1)) •
            E.edges.F.P.normal (time τ ε q) +
          (ε * (Real.pi * (m:ℝ) * deriv flatTime q.1 * w.1 / 2 + w.2 / 2)) •
            normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) ∧
      nativeCoorientedDet O T β (sourceMap τ ε q) =
        (-Real.pi * (m:ℝ) * deriv flatTime q.1 /
          (2 * edgeScale (time τ ε q))) *
          normalDet (E.edges.F.P.normal (time τ ε q))
            (normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) ∧
      nativeCoorientedSign O T β (sourceMap τ ε q) =
        -((SignType.sign m : SignType) : ℤ) :=
  nativeSignedIntegerSheetCrossingTarget_holds

/-- Fully expanded literal original native data and conclusion. -/
theorem exact_raw_native_signed_integer_ledger :
  ∀ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room Ui τ ε m V →
    multiInsertionLaws room Ui τ ε η m V D Vg →
    let β := multiReplacement room τ ε η D m
    let K := (added_source_finite m).toFinset
    (∑ q ∈ K, nativeCoorientedSign O T β (sourceMap τ ε q)) =
      -(K.card : ℤ) * ((SignType.sign m : SignType) : ℤ) ∧
    ∀ q ∈ addedSource m, ∀ q' ∈ addedSource m,
      nativeCoorientedSign O T β (sourceMap τ ε q) ≠
        -nativeCoorientedSign O T β (sourceMap τ ε q') :=
  nativeSignedIntegerLedgerTarget_holds

/-- Literal original source and original sphere parameters, with the pair definition expanded. -/
theorem literal_original_native_signed_crossing_consumer :
  ∀ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room Ui τ ε m V →
    multiInsertionLaws room Ui τ ε η m V D Vg →
    let β := multiReplacement room τ ε η D m
    NativeIntegerOriginalSheetCrossings room τ ε m β ∧
    InjOn (fun q => (sourceMap τ ε q, room.sphere.chart (time τ ε q, ε/2))) (addedSource m) ∧
    ∀ q ∈ addedSource m,
      β (sourceMap τ ε q) ∈ O ∧
      normalSlice O T a (room.sphere.chart (time τ ε q, ε/2)) =
        β (sourceMap τ ε q) ∧
      ambientNormal O T (β (sourceMap τ ε q)) = a.val ∧
      (∀ w : ActualBoundaryTwistStrip.Plane,
        nativeNormalReading O T β (sourceMap τ ε q)
          (fderiv ℝ (sourceMap τ ε) q w) =
          (ε * (-Real.pi * (m:ℝ) * deriv flatTime q.1 * w.1)) •
            E.edges.F.P.normal (time τ ε q) +
          (ε * (Real.pi * (m:ℝ) * deriv flatTime q.1 * w.1 / 2 + w.2 / 2)) •
            normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) ∧
      nativeCoorientedDet O T β (sourceMap τ ε q) =
        (-Real.pi * (m:ℝ) * deriv flatTime q.1 /
          (2 * edgeScale (time τ ε q))) *
          normalDet (E.edges.F.P.normal (time τ ε q))
            (normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) ∧
      nativeCoorientedSign O T β (sourceMap τ ε q) =
        -((SignType.sign m : SignType) : ℤ) :=
  nativeSignedIntegerSheetCrossingTarget_holds

end Poincare4D.ActualIntegerSignedCrossing
