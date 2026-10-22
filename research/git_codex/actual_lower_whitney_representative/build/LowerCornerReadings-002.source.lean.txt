import ActualLowerWhitneyClass

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open PrescribedCornerImmersion OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The actual prescribed column 1 is tangent to the FIRST sheet along its
first edge: its first original normal reading vanishes, literally. -/
theorem actual_corner_column_one_first_normal {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ → X)
    {ε : ℝ} (H : WholeWhitneyCollar.Plane → X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : WholeWhitneyCollar.Plane // z ∈ openSquare ε}) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (H z.val)
      (actualNormalVector O T Q S a b C A B H hH z 1) = 0 := by
  have hsrc := hH.image_source z.val z.property
  have he : C.chart =ᶠ[𝓝 (H z.val)] pairedNormal O T Q S a b := by
    filter_upwards [C.chart.open_source.mem_nhds hsrc] with y hy
    exact C.coordinate_eq hy
  have hd := he.mfderiv_eq (I:=𝓡∂ 4) (I':=𝓘(ℝ,E2×E2))
  have hc := actualNormalVector_chart_coordinates O T Q S a b C A B H hH z 1
  have hcoord : chartNormedDerivative O T Q S a b C (H z.val) hsrc
      (actualNormalVector O T Q S a b C A B H hH z 1) =
      (0,Poincare4D.MixedCornerFrame.quarterTurn
        (firstCoordinateVelocity O T Q S a b C A z.val.1)) :=
    hc.trans (by simp [coordinateNormalVector])
  change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (H z.val)
    (actualNormalVector O T Q S a b C A B H hH z 1)) = _ at hcoord
  rw [hd,pairedNormal_derivative O T Q S a b
    (C.source_subset hsrc).1 (C.source_subset hsrc).2] at hcoord
  exact congrArg Prod.fst hcoord

/-- Actual surviving coordinate of the old first-sheet arc velocity.
The local chart is the literal paired-normal chart, not an abstract frame. -/
theorem actual_first_arc_second_normal_reading {p : X}
    (C : ActualCornerChart O T Q S a b p) (A : ℝ → X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A) (t : ℝ)
    (hsrc : A t ∈ C.chart.source) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t 1) =
        firstCoordinateVelocity O T Q S a b C A t := by
  let f : ℝ → E2 := fun q => (C.chart (A q)).2
  let G := ambientNormal Q S
  have hf : HasDerivAt f (firstCoordinateVelocity O T Q S a b C A t) t :=
    (chart_curve_differentiableAt O T Q S a b C A hA t hsrc).snd.hasFDerivAt.hasDerivAt
  have he : (fun q : ℝ => G (A q)) =ᶠ[𝓝 t] (fun q => f q + b.val) := by
    have hn := hA.continuous.continuousAt.eventually (C.chart.open_source.mem_nhds hsrc)
    filter_upwards [hn] with q hq
    have hc := congrArg Prod.snd (C.coordinate_eq hq)
    change f q = G (A q) - b.val at hc
    exact (eq_sub_iff_add_eq.mp hc).symm
  have hg : HasDerivAt (fun q : ℝ => G (A q))
      (firstCoordinateVelocity O T Q S a b C A t) t :=
    (hf.add_const b.val).congr_of_eventuallyEq he
  have hG := ambientNormal_smoothAt Q S (C.source_subset hsrc).2
  have hc := mfderiv_comp t (hG.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  have hh := DFunLike.congr_fun hc 1
  have hh' : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (G ∘ A) t 1 =
      firstCoordinateVelocity O T Q S a b C A t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun q : ℝ => G (A q)) t 1 = _
    rw [hg.hasFDerivAt.fderiv]
    simp
  exact hh.symm.trans hh'

theorem zero_lower_corner_axis_mem
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (F : FourCornerJoins O T Q S a b A γL γR) {t : ℝ}
    (ht : t ∈ Ioo (-F.width) F.width) : (t,0) ∈ openSquare F.C₀.radius := by
  have h := zero_upper_corner_axis_mem O T Q S a b A F ht
  exact ⟨h.2,h.1⟩

/-- The actual original corner column survives in the SAME whole lower
quotient. This does not yet identify the orientation of the canonical
sphere-cross class relative to it. -/
theorem actual_whole_zero_lower_corner_class
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : t < E.edges.F.width/8) :
    let htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
      ⟨by linarith [ht.1,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
    (Submodule.Quotient.mk
      (tangentSpaceCast (𝓡∂ 4) (E.edges.F.C₀.map (t,0)) (W.collar.map (diam t))
        (actualNormalVector O T Q S a b E.edges.F.C₀.chart
          A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch
            ⟨(t,0),zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1)) :
      TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) ≠ 0 := by
  dsimp only
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,E.edges.F.width_pos]
  let z : {z : WholeWhitneyCollar.Plane // z ∈ openSquare E.edges.F.C₀.radius} :=
    ⟨(t,0),zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime⟩
  let v : VFour := actualNormalVector O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z 1
  let av := firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have htC : |t| ≤ E.edges.F.C₀.radius := by
    rw [abs_of_pos ht.1]
    linarith [E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.width_pos]
  have hbaseArc : E.edges.F.C₀.map (t,0) = A.arcs.leftExtension t :=
    E.edges.F.C₀.patch.first_edge t htC
  have hbaseSlice : E.edges.F.C₀.map (t,0) = normalSlice O T a (γL t) :=
    hbaseArc.trans (E.edges.F.left_arc t).symm
  have hbaseWhole : E.edges.F.C₀.map (t,0) = W.collar.map (diam t) :=
    hbaseArc.trans (W.collar.left t hcc).symm
  have hfirst := actual_corner_column_one_first_normal O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z
  have hsecond := actual_corner_whitney_normal_reading O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z
  have hsheet : v ∈ originalSheetTangent O T a (γL t) := by
    change v ∈ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)).range
    rw [←ambientNormal_ker_eq_slice_range O T a (γL t)]
    change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a (γL t)) v = 0
    rw [←hbaseSlice]
    exact hfirst
  have hJ : t ∈ Ioo (-2*E.edges.F.C₀.radius) (2*E.edges.F.C₀.radius) := z.property.1
  have hav : av ≠ 0 := first_curve_coordinate_velocity_ne_zero O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.left_smooth A.left_sheet isOpen_Ioo
    (fun q hq => (E.edges.F.C₀.patch.curves_source q hq).1) hJ
    (RawIntervalCorner.velocity_ne_zero_at _ t (A.arcs.left_regular t hcc))
  have hread := actual_first_arc_second_normal_reading O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.left_smooth t (E.edges.F.C₀.patch.curves_source t hJ).1
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  have hline := (actual_whole_open_edge_lines_of_germs W hG ht).1.1
  intro hzero
  change (Submodule.Quotient.mk v : VFour ⧸
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) = 0 at hzero
  have hdisk := (Submodule.Quotient.mk_eq_zero
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range).mp hzero
  have hin : v ∈ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) := by
    rw [←hline]
    exact ⟨hdisk,hsheet⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hin
  have he := congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)) hc
  rw [map_smul,hread,←hbaseArc] at he
  have hrot : c • av = normalQuarterTurn av :=
    he.trans (hsecond.trans (quarter_turn_identification _))
  have hpos := normal_quarter_turn_det_pos hav
  have hzeroDet : normalDet av (normalQuarterTurn av) = 0 := by
    rw [←hrot]
    simp only [normalDet,PiLp.smul_apply,smul_eq_mul]
    ring
  linarith

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actual_whole_zero_lower_corner_class
