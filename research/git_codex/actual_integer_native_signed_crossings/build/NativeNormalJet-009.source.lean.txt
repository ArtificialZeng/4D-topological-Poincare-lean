import IntegerSignedCrossingTarget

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


/-- Actual tube reading on the actual open chart source. -/
theorem room_normal_value (room : NativeRoom A E W F N B)
    (x : ActualBoundaryTwistStrip.Four) (hx : x∈room.chart.source) :
    ambientNormal O T (room.chart x)=a.val+x 2 • E.edges.F.P.normal (x 0)+
      x 3 • normalQuarterTurn (E.edges.F.P.normal (x 0)) := by
  obtain ⟨_,z,hz,he⟩ := room.formula x hx
  rw [he]
  exact (ambientNormal_wholeTube O T (z,room.sphere.chart (x 0,x 1))).trans hz

/-- Differentiating the original tube formula where both normal coordinates vanish. -/
theorem room_normal_jet (room : NativeRoom A E W F N B)
    (x v : ActualBoundaryTwistStrip.Four) (hx : x∈room.chart.source)
    (hx2 : x 2=0) (hx3 : x 3=0) :
    mfderiv JFour 𝓘(ℝ,E2) (ambientNormal O T) (room.chart x)
      (mfderiv sourceModel JFour room.chart x v)=
      v 2 • E.edges.F.P.normal (x 0)+v 3 • normalQuarterTurn (E.edges.F.P.normal (x 0)) := by
  let n : ActualBoundaryTwistStrip.Four → E2 := fun y => E.edges.F.P.normal (y 0)
  let j : ActualBoundaryTwistStrip.Four → E2 := fun y => normalQuarterTurn (n y)
  have hn : DifferentiableAt ℝ n x :=
    (E.edges.F.P.normal_smooth.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).differentiable (by simp) x
  have hjc : ContDiff ℝ ∞ (normalQuarterTurn : E2→E2) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun u : E2 => -u 1)
      fun_prop
    · change ContDiff ℝ ∞ (fun u : E2 => u 0)
      fun_prop
  have hj : DifferentiableAt ℝ j x := hjc.differentiable (by simp) _ |>.comp x hn
  have hc (i : Fin 4) : HasFDerivAt (fun y : ActualBoundaryTwistStrip.Four => y i)
      (ContinuousLinearMap.proj (R:=ℝ) i) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) i).hasFDerivAt
  have h2 := (hc 2).smul hn.hasFDerivAt
  have h3 := (hc 3).smul hj.hasFDerivAt
  have hf := ((hasFDerivAt_const a.val x).add h2).add h3
  have heq : (ambientNormal O T ∘ room.chart)=ᶠ[𝓝 x]
      (fun y => a.val+y 2 • n y+y 3 • j y) := by
    filter_upwards [room.chart.open_source.mem_nhds hx] with y hy
    exact room_normal_value room y hy
  have hder := (hf.congr_of_eventuallyEq heq).fderiv
  have hchart := (room.smooth.contMDiffAt (room.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hnormal := (ambientNormal_smoothAt O T (room.target_tube (room.chart.map_source hx))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x hnormal hchart
  calc
    _ = mfderiv sourceModel 𝓘(ℝ,E2) (ambientNormal O T ∘ room.chart) x v := by
      rw [hcomp]
      rfl
    _ = _ := by
      rw [mfderiv_eq_fderiv,hder]
      change (0 + (x 2 • fderiv ℝ n x + (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) 2).smulRight (n x)) +
        (x 3 • fderiv ℝ j x + (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) 3).smulRight (j x)) : ActualBoundaryTwistStrip.Four →L[ℝ] E2) v = _
      simp [hx2,hx3,n,j]

end Poincare4D.ActualIntegerSignedCrossing
#print axioms Poincare4D.ActualIntegerSignedCrossing.room_normal_jet
