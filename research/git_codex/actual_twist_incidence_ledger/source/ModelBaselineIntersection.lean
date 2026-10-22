import TwistIncidenceNextTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistIncidenceLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualTwistIncidenceNextSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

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


theorem complete_baseline_intersection (q : ActualBoundaryTwistStrip.Plane) :
    ((completePatch q) 1=0 ∧ (completePatch q) 3=0) ↔ completePatch q=straightBaseline q := by
  constructor
  · intro h
    have hps : amplitude q.2*Real.sin (angle q.1)=0 := h.1
    have h4 : -amplitude q.2*Real.sin (angle q.1)/2+
        q.2*amplitude q.2*(1-Real.cos (angle q.1))=0 := h.2
    have hpc : amplitude q.2*(Real.cos (angle q.1)-1)=0 := by
      by_cases hv : q.2=0
      · simp [hv,amplitude]
      · have hz : q.2*(amplitude q.2*(1-Real.cos (angle q.1)))=0 := by nlinarith
        have hh := (mul_eq_zero.mp hz).resolve_left hv
        nlinarith
    ext i
    fin_cases i
    · rfl
    · exact h.1
    · change q.2+amplitude q.2*(Real.cos (angle q.1)-1)=q.2
      rw [hpc,add_zero]
    · exact h.2
  · intro he
    rw [he]
    simp [straightBaseline]

theorem modelBaselineIntersectionTarget_holds : modelBaselineIntersectionTarget := by
  intro sg q
  constructor
  · intro h
    cases sg
    · exact (complete_baseline_intersection q).mp h
    · have hn : (completePatch q) 1=0 ∧ (completePatch q) 3=0 := by
        constructor
        · simpa [patch,Fplus,ActualPositiveBoundaryTwist.T] using h.1
        · simpa [patch,Fplus,ActualPositiveBoundaryTwist.T] using h.2
      change ActualPositiveBoundaryTwist.T (completePatch q)=straightBaseline q
      rw [(complete_baseline_intersection q).mp hn,T_baseline]
  · intro he
    rw [he]
    simp [straightBaseline]
end Poincare4D.ActualTwistIncidenceLedger
