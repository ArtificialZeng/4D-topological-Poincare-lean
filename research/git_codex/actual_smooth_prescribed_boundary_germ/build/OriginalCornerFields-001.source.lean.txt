import ActualCornerSmooth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec

/-- The actual selected zero corner has ONE smooth 2-variable native field
whose restrictions to BOTH incident edges are the old corner column one. -/
def originalZeroField (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∀ z : ℝ×ℝ,TangentSpace JFour (E.edges.F.C₀.map z) :=
  cornerSection E.edges.F.C₀.chart A.arcs.leftExtension A.arcs.rightExtension
    E.edges.F.C₀.map E.edges.F.C₀.patch 1

def originalOneField (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∀ z : ℝ×ℝ,TangentSpace JFour (E.edges.F.C₁.map z) :=
  cornerSection E.edges.F.C₁.chart (fun t=>A.arcs.leftExtension (1-t))
    (fun t=>A.arcs.rightExtension (1-t)) E.edges.F.C₁.map E.edges.F.C₁.patch 1

theorem originalZeroField_smooth (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContMDiffOn planeModel JFour.tangent ∞
      (fun z=>(⟨E.edges.F.C₀.map z,originalZeroField E z⟩ : TangentBundle JFour X))
      (openSquare E.edges.F.C₀.radius) :=
  cornerSection_smoothOn E.edges.F.C₀.chart _ _ A.arcs.left_smooth A.arcs.right_smooth
    E.edges.F.C₀.map E.edges.F.C₀.patch 1

theorem originalOneField_smooth (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContMDiffOn planeModel JFour.tangent ∞
      (fun z=>(⟨E.edges.F.C₁.map z,originalOneField E z⟩ : TangentBundle JFour X))
      (openSquare E.edges.F.C₁.radius) :=
  cornerSection_smoothOn E.edges.F.C₁.chart _ _
    (A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id))
    (A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id))
    E.edges.F.C₁.map E.edges.F.C₁.patch 1

theorem originalZeroField_axes (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) :
    originalZeroField E (cornerAxis side q)=zeroCornerNative E side q :=
  cornerSection_value _ _ _ _ _ _ _ (zero_axis_mem E side q)

theorem originalOneField_axes (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) :
    originalOneField E (cornerAxis side q)=oneCornerNative E side q :=
  cornerSection_value _ _ _ _ _ _ _ (one_axis_mem E side q)

/-- The old clamp is genuinely zero on a neighborhood of each retained
zero-corner segment, so both branches are exact restrictions of ONE field. -/
theorem edgeCurve_zero_corner (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (c : ℝ) (side : Bool) (t : unitInterval) (ht : (t:ℝ)≤endpointRoom E/4) :
    ∃ q : CornerRoom E,(q:ℝ)=(t:ℝ) ∧
      edgeCurve E c side t=(⟨E.edges.F.C₀.map (cornerAxis side q),
        originalZeroField E (cornerAxis side q)⟩ : TangentBundle JFour X) := by
  let q : CornerRoom E := ⟨t,t.property.1,by linarith [endpointRoom_pos E]⟩
  have hhalf : (t:ℝ)≤endpointRoom E/2 := by linarith [endpointRoom_pos E]
  have hq : clippedCornerTime E t=q := Subtype.ext (min_eq_left hhalf)
  refine ⟨q,rfl,?_⟩
  rw [edgeCurve,ite_eq_left hhalf]
  unfold zeroBlendCurve
  rw [hq]
  dsimp only
  rw [cornerCutoff_zero (endpointRoom_pos E) ht]
  simp only [sub_zero,one_smul,zero_smul,add_zero]
  rw [originalZeroField_axes]
  apply Bundle.TotalSpace.ext (zeroCorner_base E side q).symm
  exact HEq.rfl

theorem edgeCurve_one_corner (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (c : ℝ) (side : Bool) (t : unitInterval) (ht : 1-endpointRoom E/4≤(t:ℝ)) :
    ∃ q : CornerRoom E,(q:ℝ)=1-(t:ℝ) ∧
      edgeCurve E c side t=(⟨E.edges.F.C₁.map (cornerAxis side q),
        originalOneField E (cornerAxis side q)⟩ : TangentBundle JFour X) := by
  let q : CornerRoom E := ⟨1-(t:ℝ),by linarith [t.property.2],by linarith [endpointRoom_pos E]⟩
  have hno : ¬(t:ℝ)≤endpointRoom E/2 := by linarith [endpointRoom_le_quarter E]
  have hhalf : 1-endpointRoom E/2≤(t:ℝ) := by linarith [endpointRoom_pos E]
  have hq : clippedCornerTime E (reverseTime t)=q := Subtype.ext (min_eq_left (by
    change 1-(t:ℝ)≤endpointRoom E/2
    linarith [endpointRoom_pos E]))
  refine ⟨q,rfl,?_⟩
  rw [edgeCurve,ite_eq_right hno,ite_eq_left hhalf]
  unfold oneBlendCurve
  rw [hq]
  dsimp only
  have hu : cornerCutoff (endpointRoom E) (q:ℝ)=0 :=
    cornerCutoff_zero (endpointRoom_pos E) (by change 1-(t:ℝ)≤endpointRoom E/4; linarith)
  rw [hu]
  simp only [sub_zero,one_smul,zero_smul,add_zero]
  rw [originalOneField_axes]
  apply Bundle.TotalSpace.ext (oneCorner_base E side q).symm
  exact HEq.rfl
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
