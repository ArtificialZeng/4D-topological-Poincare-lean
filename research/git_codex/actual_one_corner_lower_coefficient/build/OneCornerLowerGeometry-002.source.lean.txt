import OneCornerReflectedReadings

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOneCornerLowerCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open PrescribedCornerImmersion OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

def oneCornerVelocity (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E2 :=
  firstCoordinateVelocity O T Q S a b E.edges.F.C₁.chart
    (fun σ => A.arcs.leftExtension (1-σ)) (1-t)

def oneCornerVector (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) : VFour :=
  let htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
    ⟨by linarith [ht.2,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
  actualNormalVector O T Q S a b E.edges.F.C₁.chart
    (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
    E.edges.F.C₁.map E.edges.F.C₁.patch
      ⟨(1-t,0),one_lower_corner_axis_mem E.edges.F htime⟩ 1

/-- All tangent basepoints are the same actual point, before any vector cast. -/
theorem actual_one_corner_basepoints (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    E.edges.F.C₁.map (1-t,0) = A.arcs.leftExtension t ∧
    E.edges.F.C₁.map (1-t,0) = normalSlice O T a (γL t) ∧
    E.edges.F.C₁.map (1-t,0) = W.collar.map (diam t) := by
  have htC : |1-t| ≤ E.edges.F.C₁.radius := by
    rw [abs_of_pos (by linarith [ht.2])]
    linarith [E.edges.F.width_pos,E.edges.F.width_one,
      E.edges.F.C₁.width_le_radius,E.edges.F.C₁.width_pos]
  have hbase : E.edges.F.C₁.map (1-t,0) = A.arcs.leftExtension t := by
    simpa only [sub_sub_cancel] using E.edges.F.C₁.patch.first_edge (1-t) htC
  exact ⟨hbase,hbase.trans (E.edges.F.left_arc t).symm,
    hbase.trans (W.collar.left t ⟨ht.1.le,ht.2.le⟩).symm⟩

/-- Literal first normal coordinate zero and second normal coordinate the
quarter turn of the true REFLECTED first-arc coordinate velocity. -/
theorem actual_one_corner_vector_readings (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    oneCornerVector E t ht hsmall ∈ originalSheetTangent O T a (γL t) ∧
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
      (oneCornerVector E t ht hsmall) = normalQuarterTurn (oneCornerVelocity E t) := by
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  let z : {z : WholeWhitneyCollar.Plane // z ∈ openSquare E.edges.F.C₁.radius} :=
    ⟨(1-t,0),one_lower_corner_axis_mem E.edges.F htime⟩
  have hbase := actual_one_corner_basepoints W t ht hsmall
  have hfirst := actual_corner_column_one_first_normal O T Q S a b E.edges.F.C₁.chart
    (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
    E.edges.F.C₁.map E.edges.F.C₁.patch z
  have hsecond := actual_corner_whitney_normal_reading O T Q S a b E.edges.F.C₁.chart
    (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
    E.edges.F.C₁.map E.edges.F.C₁.patch z
  constructor
  · change oneCornerVector E t ht hsmall ∈
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)).range
    rw [←ambientNormal_ker_eq_slice_range O T a (γL t)]
    change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a (γL t)) _ = 0
    rw [←hbase.2.1]
    exact hfirst
  · rw [←hbase.1]
    exact hsecond.trans (quarter_turn_identification _)

theorem actual_one_corner_velocity_ne_zero (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    oneCornerVelocity E t ≠ 0 := by
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  have hz := one_lower_corner_axis_mem E.edges.F htime
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun σ => A.arcs.leftExtension (1-σ)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have hr : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (fun σ => A.arcs.leftExtension (1-σ)) (1-t)) :=
    RawIntervalCorner.curve_reverse_regular_at _ A.arcs.left_smooth (1-t)
      (by rw [sub_sub_cancel]; exact A.arcs.left_regular t ⟨ht.1.le,ht.2.le⟩)
  exact first_curve_coordinate_velocity_ne_zero O T Q S a b E.edges.F.C₁.chart
    (fun σ => A.arcs.leftExtension (1-σ)) hs (fun σ => A.left_sheet (1-σ)) isOpen_Ioo
    (fun q hq => (E.edges.F.C₁.patch.curves_source q hq).1) hz.1
    (RawIntervalCorner.velocity_ne_zero_at _ (1-t) hr)

/-- Actual original column 1 survives in the SAME whole disk quotient. -/
theorem actual_one_corner_lower_class_ne_zero (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    oneCornerLowerClass W t ht hsmall ≠ 0 := by
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  let v := oneCornerVector E t ht hsmall
  let av := oneCornerVelocity E t
  have hread := actual_one_corner_forward_reading E.edges.F t htime
  have hdata := actual_one_corner_vector_readings W t ht hsmall
  have hav := actual_one_corner_velocity_ne_zero E t ht hsmall
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  have hline := (actual_whole_open_edge_lines_of_germs W hG ht).1.1
  intro hzero
  change (Submodule.Quotient.mk v : VFour ⧸
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) = 0 at hzero
  have hdisk := (Submodule.Quotient.mk_eq_zero
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range).mp hzero
  have hin : v ∈ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) := by
    rw [←hline]
    exact ⟨hdisk,hdata.1⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hin
  have he := congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)) hc
  rw [map_smul,hread] at he
  have hrot : c • (-av) = normalQuarterTurn av := he.trans hdata.2
  have hpos := normal_quarter_turn_det_pos hav
  have hzeroDet : normalDet av (normalQuarterTurn av) = 0 := by
    rw [←hrot]
    simp only [normalDet,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
    ring
  linarith

end Poincare4D.ActualOneCornerLowerCoefficient
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.actual_one_corner_lower_class_ne_zero
