import IntegerLedgerTarget
import NativeCrossing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerPostInsertionLedger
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
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

open ActualIntegerLedgerNextSpec ActualIntegerGlobalInsertion
open ActualTwistIncidenceLedger ActualGlobalPostInsertionLedger ActualPostInsertionSelfpairSpec
open ActualTwistInsertionDispatch ActualNativeSheetCrossing ActualSheetCrossingTransversalitySpec
theorem integer_baseline_intersection (m : ℤ) (q : ActualBoundaryTwistStrip.Plane) :
    (((multiPatch m) q) 1=0 ∧ ((multiPatch m) q) 3=0) ↔ (multiPatch m) q=straightBaseline q := by
  constructor
  · intro h
    have hps : amplitude q.2*Real.sin (angle_m m q.1)=0 := h.1
    have h4 : -amplitude q.2*Real.sin (angle_m m q.1)/2+
        q.2*amplitude q.2*(1-Real.cos (angle_m m q.1))=0 := h.2
    have hpc : amplitude q.2*(Real.cos (angle_m m q.1)-1)=0 := by
      by_cases hv : q.2=0
      · simp [hv,amplitude]
      · have hz : q.2*(amplitude q.2*(1-Real.cos (angle_m m q.1)))=0 := by nlinarith
        have hh := (mul_eq_zero.mp hz).resolve_left hv
        nlinarith
    ext i
    fin_cases i
    · rfl
    · exact h.1
    · change q.2+amplitude q.2*(Real.cos (angle_m m q.1)-1)=q.2
      rw [hpc,add_zero]
    · exact h.2
  · intro he
    rw [he]
    simp [straightBaseline]

theorem integer_inside_collision (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (z : ℂ) (hz : z∈sourcePatch room.delta) :
    multiNative room τ ε m q=B.beta z ↔ z=sourceMap τ ε q ∧ multiPatch m q=straightBaseline q := by
  obtain ⟨_,_,hsrc,hbeta,_,_⟩ := (collarReadout_holds room).2.2 z hz
  have hs := (hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.1
  have hiff : multiNative room τ ε m q=B.beta z ↔ affine τ ε (multiPatch m q)=baselineCoordinate z := by
    change room.chart (affine τ ε (multiPatch m q))=B.beta z ↔ _
    constructor
    · intro he; exact room.chart.injOn hs hsrc (he.trans hbeta)
    · intro he; rw [he,←hbeta]
  rw [hiff]
  constructor
  · intro heq
    have he : ε≠0 := hf.1.ne'
    have h1 : (multiPatch m q) 1=0 := by
      have hh := congrArg (fun x : ActualBoundaryTwistStrip.Four=>x 1) heq
      have hm : ε*(multiPatch m q) 1=0 := by simpa [affine,baselineCoordinate] using hh
      exact (mul_eq_zero.mp hm).resolve_left he
    have h3 : (multiPatch m q) 3=0 := by
      have hh := congrArg (fun x : ActualBoundaryTwistStrip.Four=>x 3) heq
      have hm : ε*(multiPatch m q) 3=0 := by simpa [affine,baselineCoordinate] using hh
      exact (mul_eq_zero.mp hm).resolve_left he
    have hp := (integer_baseline_intersection m q).mp ⟨h1,h3⟩
    refine ⟨?_,hp⟩
    apply baselineCoordinate_injective
    exact heq.symm.trans ((congrArg (affine τ ε) hp).trans (original_source_baselineCoordinate τ ε q).symm)
  · rintro ⟨rfl,hb⟩
    rw [hb,show sourceMap τ ε q=planeCoordinates.symm (oldSource τ ε q) from rfl,original_source_baselineCoordinate]

theorem integer_same_fitting_collision (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (z : ℂ) (hz : z∈complexLens) :
    multiNative room τ ε m q=B.beta z ↔ z=sourceMap τ ε q ∧ multiPatch m q=straightBaseline q := by
  by_cases hp : z∈sourcePatch room.delta
  · exact integer_inside_collision room m hf q hq z hp
  · constructor
    · intro he
      have hin := (hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.2.2
      exact (Set.disjoint_left.mp hdis hin ⟨z,⟨hz,hp⟩,he.symm⟩).elim
    · intro he
      apply False.elim
      apply hp
      rw [he.1]
      exact sourcePoint_in_P room hf.2.2.2.1 (hf.2.2.1 hq)
#print axioms integer_same_fitting_collision
end Poincare4D.ActualIntegerPostInsertionLedger
