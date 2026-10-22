import BoundaryCutoff
import BoundaryNativeGluing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- A genuine compact physical corner-parameter interval, including the
corner itself. It is a subinterval of the actual chosen old patch. -/
abbrev CornerRoom (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :=
  ↥(Icc (0:ℝ) (endpointRoom E))

def cornerAxis (upperSide : Bool) (q : ℝ) : WholeWhitneyCollar.Plane :=
  if upperSide then (0,q) else (q,0)

theorem cornerAxis_continuous (side : Bool) : Continuous (cornerAxis side) := by
  cases side
  · exact continuous_id.prodMk continuous_const
  · exact continuous_const.prodMk continuous_id

theorem cornerRoom_time_mem (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (q : CornerRoom E) : (q:ℝ) ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
  have h0 := q.property.1
  have h1 := q.property.2
  have he := endpointRoom_lt_eighth E
  constructor <;> linarith [E.edges.F.width_pos]

theorem zero_axis_mem (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) : cornerAxis side q ∈ openSquare E.edges.F.C₀.radius := by
  cases side
  · exact zero_lower_corner_axis_mem O T Q S a b A E.edges.F (cornerRoom_time_mem E q)
  · exact zero_upper_corner_axis_mem O T Q S a b A E.edges.F (cornerRoom_time_mem E q)

theorem one_axis_mem (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) : cornerAxis side q ∈ openSquare E.edges.F.C₁.radius := by
  have ht : 1-(1-(q:ℝ)) ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    simpa only [sub_sub_cancel] using cornerRoom_time_mem E q
  cases side
  · change ((q:ℝ),0) ∈ openSquare E.edges.F.C₁.radius
    simpa only [sub_sub_cancel] using one_lower_corner_axis_mem E.edges.F ht
  · change (0,(q:ℝ)) ∈ openSquare E.edges.F.C₁.radius
    simpa only [sub_sub_cancel] using one_upper_corner_axis_mem O T Q S a b A E.edges.F ht

/-- The ACTUAL old prescribed corner column ONE, on its original complete
closed near-corner axis, including q=0. No free normal frame is substituted. -/
def zeroCornerNative (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) :
    TangentSpace JFour (E.edges.F.C₀.map (cornerAxis side q)) :=
  actualNormalVector O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch
      ⟨cornerAxis side q,zero_axis_mem E side q⟩ 1

def oneCornerNative (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) :
    TangentSpace JFour (E.edges.F.C₁.map (cornerAxis side q)) :=
  actualNormalVector O T Q S a b E.edges.F.C₁.chart
    (fun t => A.arcs.leftExtension (1-t)) (fun t => A.arcs.rightExtension (1-t))
    E.edges.F.C₁.map E.edges.F.C₁.patch
      ⟨cornerAxis side q,one_axis_mem E side q⟩ 1

/-- Genuine total-tangent-bundle continuity of each of the FOUR original
corner-column lifts, proved through the native old chart derivative. -/
theorem zeroCornerNative_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) : Continuous (fun q : CornerRoom E =>
      (⟨E.edges.F.C₀.map (cornerAxis side q),zeroCornerNative E side q⟩ : TangentBundle JFour X)) := by
  have hm : Continuous (fun q : CornerRoom E =>
      (⟨cornerAxis side q,zero_axis_mem E side q⟩ : ↥(openSquare E.edges.F.C₀.radius))) :=
    ((cornerAxis_continuous side).comp continuous_subtype_val).subtype_mk _
  exact (actualNormalVector_continuous O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.rightExtension A.arcs.left_smooth A.arcs.right_smooth
      E.edges.F.C₀.map E.edges.F.C₀.patch 1).comp hm

theorem oneCornerNative_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) : Continuous (fun q : CornerRoom E =>
      (⟨E.edges.F.C₁.map (cornerAxis side q),oneCornerNative E side q⟩ : TangentBundle JFour X)) := by
  have hm : Continuous (fun q : CornerRoom E =>
      (⟨cornerAxis side q,one_axis_mem E side q⟩ : ↥(openSquare E.edges.F.C₁.radius))) :=
    ((cornerAxis_continuous side).comp continuous_subtype_val).subtype_mk _
  exact (actualNormalVector_continuous O T Q S a b E.edges.F.C₁.chart
    (fun t => A.arcs.leftExtension (1-t)) (fun t => A.arcs.rightExtension (1-t))
    (A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id))
    (A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id))
      E.edges.F.C₁.map E.edges.F.C₁.patch 1).comp hm

def cornerOrigin (E : OpenTwoMatchedEdges O T Q S a b A γL γR) : CornerRoom E :=
  ⟨0,le_rfl,(endpointRoom_pos E).le⟩

/-- At each corner BOTH genuine branch lifts have exactly the same native
value and base. Their common limit is an original column, not an arbitrary
quotient representative or a free global section. -/
theorem zero_corner_common_value (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    (⟨E.edges.F.C₀.map (cornerAxis false (cornerOrigin E)),
      zeroCornerNative E false (cornerOrigin E)⟩ : TangentBundle JFour X) =
    (⟨E.edges.F.C₀.map (cornerAxis true (cornerOrigin E)),
      zeroCornerNative E true (cornerOrigin E)⟩ : TangentBundle JFour X) := rfl

theorem one_corner_common_value (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    (⟨E.edges.F.C₁.map (cornerAxis false (cornerOrigin E)),
      oneCornerNative E false (cornerOrigin E)⟩ : TangentBundle JFour X) =
    (⟨E.edges.F.C₁.map (cornerAxis true (cornerOrigin E)),
      oneCornerNative E true (cornerOrigin E)⟩ : TangentBundle JFour X) := rfl

theorem zero_corner_native_limit (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) : Tendsto (fun q : CornerRoom E =>
      (⟨E.edges.F.C₀.map (cornerAxis side q),zeroCornerNative E side q⟩ : TangentBundle JFour X))
      (𝓝 (cornerOrigin E))
      (𝓝 (⟨E.edges.F.C₀.map (cornerAxis false (cornerOrigin E)),
        zeroCornerNative E false (cornerOrigin E)⟩ : TangentBundle JFour X)) := by
  have h := (zeroCornerNative_continuous E side).continuousAt (x:=cornerOrigin E)
  cases side <;> exact h

theorem one_corner_native_limit (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) : Tendsto (fun q : CornerRoom E =>
      (⟨E.edges.F.C₁.map (cornerAxis side q),oneCornerNative E side q⟩ : TangentBundle JFour X))
      (𝓝 (cornerOrigin E))
      (𝓝 (⟨E.edges.F.C₁.map (cornerAxis false (cornerOrigin E)),
        oneCornerNative E false (cornerOrigin E)⟩ : TangentBundle JFour X)) := by
  have h := (oneCornerNative_continuous E side).continuousAt (x:=cornerOrigin E)
  cases side <;> exact h

variable {W : OpenWholeCollar O T Q S a b E}
  {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

theorem beta_upper_normal_ne_zero (B : ProtectedGenericDisk W.collar F N)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (Submodule.Quotient.mk (tangentSpaceCast JFour (normalSlice Q S b (γR t))
      (B.beta (planeCoordinates.symm (upper t)))
      (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
      DiskNormalQuotient B.beta (planeCoordinates.symm (upper t))) ≠ 0 := by
  have hp := (upperFrontier ⟨t,ht.1.le,ht.2.le⟩).property
  apply quotient_nonzero_transfer (beta_frontier_range B hp)
  have hh := actual_whole_upper_quarter_class_of_germs W
    (actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W) ht
  convert hh using 1 <;> rfl

/-- The actual ZERO upper blend is nonzero in the SAME final beta quotient
for every real blend parameter; the corner source is the old upper axis. -/
theorem beta_zero_upper_blend (B : ProtectedGenericDisk W.collar F N)
    {t : ℝ} (ht : t ∈ Ioo 0 (endpointRoom E)) (u : ℝ) :
    let htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
      ⟨by linarith [(zero_time ht).1.1,E.edges.F.width_pos],
        by linarith [(zero_time ht).2,E.edges.F.width_pos]⟩
    (Submodule.Quotient.mk ((1-u) •
      (tangentSpaceCast JFour (E.edges.F.C₀.map (0,t)) (B.beta (planeCoordinates.symm (upper t)))
        (actualNormalVector O T Q S a b E.edges.F.C₀.chart
          A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch
            ⟨(0,t),zero_upper_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1)) +
      u • (tangentSpaceCast JFour (normalSlice Q S b (γR t))
        (B.beta (planeCoordinates.symm (upper t)))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))))) :
      DiskNormalQuotient B.beta (planeCoordinates.symm (upper t))) ≠ 0 := by
  dsimp only
  have hp := (upperFrontier ⟨t,(zero_time ht).1.1.le,(zero_time ht).1.2.le⟩).property
  apply quotient_nonzero_transfer (beta_frontier_range B hp)
  have hh := actual_whole_zero_upper_corner_blend_of_germs W
    (actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W)
      (zero_time ht).1 (zero_time ht).2 u
  convert hh using 1; rfl

/-- The actual ONE upper blend retains both original reversed corner arcs
and the original full normal-tube field, on the SAME literal beta quotient. -/
theorem beta_one_upper_blend (B : ProtectedGenericDisk W.collar F N)
    {t : ℝ} (ht : t ∈ Ioo (1-endpointRoom E) 1) (u : ℝ) :
    let htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
      ⟨by linarith [(one_time ht).1.2,E.edges.F.width_pos],
        by linarith [(one_time ht).2,E.edges.F.width_pos]⟩
    (Submodule.Quotient.mk ((1-u) •
      (tangentSpaceCast JFour (E.edges.F.C₁.map (0,1-t)) (B.beta (planeCoordinates.symm (upper t)))
        (actualNormalVector O T Q S a b E.edges.F.C₁.chart
          (fun q => A.arcs.leftExtension (1-q)) (fun q => A.arcs.rightExtension (1-q))
          E.edges.F.C₁.map E.edges.F.C₁.patch
            ⟨(0,1-t),one_upper_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1)) +
      u • (tangentSpaceCast JFour (normalSlice Q S b (γR t))
        (B.beta (planeCoordinates.symm (upper t)))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))))) :
      DiskNormalQuotient B.beta (planeCoordinates.symm (upper t))) ≠ 0 := by
  dsimp only
  have hp := (upperFrontier ⟨t,(one_time ht).1.1.le,(one_time ht).1.2.le⟩).property
  apply quotient_nonzero_transfer (beta_frontier_range B hp)
  have hh := actual_whole_one_upper_corner_blend_of_germs W
    (actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W)
      (one_time ht).1 (one_time ht).2 u
  convert hh using 1; rfl

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.zeroCornerNative_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.oneCornerNative_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.zero_corner_native_limit
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.one_corner_native_limit
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_upper_normal_ne_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_zero_upper_blend
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_one_upper_blend
