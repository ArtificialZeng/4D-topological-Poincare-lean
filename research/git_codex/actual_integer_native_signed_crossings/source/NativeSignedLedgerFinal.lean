import NativeSignedCrossingCore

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


/-- The finite added family is same-sign at fixed frequency, including the real empty zero branch. -/
theorem nativeSignedIntegerLedgerTarget_holds :
    nativeSignedIntegerLedgerTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room Ui τ ε η m V D Vg hf hil
  dsimp only
  constructor
  · calc
      _ = ∑ q ∈ (added_source_finite m).toFinset, -((SignType.sign m : SignType) : ℤ) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact native_added_sign room hf hil q (by simpa using hq)
      _ = _ := by simp
  · intro q hq q' hq'
    rw [native_added_sign room hf hil q hq,native_added_sign room hf hil q' hq']
    have hdata := hq
    rw [added_source_eq] at hdata
    have hm := (sine_one_frequency_and_clock m hdata.2.2).1
    rcases lt_or_gt_of_ne hm with hn | hp
    · rw [sign_eq_neg_one_iff.mpr hn]
      norm_num
    · rw [sign_eq_one_iff.mpr hp]
      norm_num

/-- The zero-frequency finite family really is empty; no fake new crossings are selected. -/
theorem zero_frequency_added_ledger_empty : (added_source_finite 0).toFinset=∅ := by
  ext q
  simp [added_source_zero]

end Poincare4D.ActualIntegerSignedCrossing
#print axioms Poincare4D.ActualIntegerSignedCrossing.nativeSignedIntegerLedgerTarget_holds
