import DeterminantReadingAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualZeroCornerLowerDeterminant
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative PrescribedCornerImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Read the actual canonical first-sheet normal class in the original
second normal chart. The positive denominator gives its actual sign. -/
theorem zeroCornerDeterminantTarget_holds : zeroCornerDeterminantTarget O T Q S a b := by
  intro A γL γR E W t ht hsmall
  dsimp only
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,E.edges.F.width_pos]
  let z : {z : WholeWhitneyCollar.Plane // z ∈ openSquare E.edges.F.C₀.radius} :=
    ⟨(t,0),zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime⟩
  let u : EuclideanSpace ℝ (Fin 4) := lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t
  let v : EuclideanSpace ℝ (Fin 4) := actualNormalVector O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z 1
  let av := firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t
  let D : WholeWhitneyCollar.Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)
  let N : EuclideanSpace ℝ (Fin 4) →L[ℝ] E2 := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have htC : |t| ≤ E.edges.F.C₀.radius := by
    rw [abs_of_pos ht.1]
    linarith [E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.width_pos]
  have hbaseArc : E.edges.F.C₀.map (t,0) = A.arcs.leftExtension t :=
    E.edges.F.C₀.patch.first_edge t htC
  have hbase : E.edges.F.C₀.map (t,0) = normalSlice O T a (γL t) :=
    hbaseArc.trans (E.edges.F.left_arc t).symm
  have hJ : t ∈ Ioo (-2*E.edges.F.C₀.radius) (2*E.edges.F.C₀.radius) := z.property.1
  have hav : av ≠ 0 := first_curve_coordinate_velocity_ne_zero O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.left_smooth A.left_sheet isOpen_Ioo
    (fun q hq => (E.edges.F.C₀.patch.curves_source q hq).1) hJ
    (RawIntervalCorner.velocity_ne_zero_at _ t (A.arcs.left_regular t hcc))
  have hden : 0 < normalDet av (normalQuarterTurn av) := normal_quarter_turn_det_pos hav
  have hread : N (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) = av :=
    actual_first_arc_second_normal_reading O T Q S a b E.edges.F.C₀.chart
      A.arcs.leftExtension A.arcs.left_smooth t (E.edges.F.C₀.patch.curves_source t hJ).1
  have hvN : N v = normalQuarterTurn av := by
    dsimp only [N,v,av]
    rw [←hbaseArc]
    exact (actual_corner_whitney_normal_reading O T Q S a b E.edges.F.C₀.chart
      A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z).trans
      (quarter_turn_identification _)
  have huS : u ∈ originalSheetTangent O T a (γL t) :=
    ⟨CanonicalSphereArcNormal.canonicalNativeNormal γL t,rfl⟩
  have hvS : v ∈ originalSheetTangent O T a (γL t) := by
    change v ∈ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)).range
    rw [←ambientNormal_ker_eq_slice_range O T a (γL t)]
    change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a (γL t)) v = 0
    rw [←hbase]
    exact actual_corner_column_one_first_normal O T Q S a b E.edges.F.C₀.chart
      A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z
  obtain ⟨c,hc,hunique⟩ := actual_zero_corner_lower_coefficient W t ht hsmall
  have hq : D.range.mkQ u = c • D.range.mkQ v := hc.2
  have hzero : D.range.mkQ (u-c•v) = 0 := by
    rw [map_sub,map_smul,hq,sub_self]
  have hD : u-c•v ∈ D.range := (Submodule.Quotient.mk_eq_zero D.range).mp hzero
  have hS : u-c•v ∈ originalSheetTangent O T a (γL t) :=
    Submodule.sub_mem _ huS (Submodule.smul_mem _ c hvS)
  have hline := (actual_whole_open_edge_lines_of_germs W
    (actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W) ht).1.1
  have hspan : u-c•v ∈ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) := by
    rw [←hline]
    exact ⟨hD,hS⟩
  have hspanE : (u-c•v : EuclideanSpace ℝ (Fin 4)) ∈
      ℝ ∙ ((mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) : EuclideanSpace ℝ (Fin 4)) := hspan
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hspanE
  have hnormal := congrArg N hk
  rw [map_smul,hread,map_sub,map_smul,hvN] at hnormal
  have hdet : actualLowerDeterminant O T Q S a b A E t =
      c * normalDet av (normalQuarterTurn av) :=
    coefficient_determinant_identity av (N u) (normalQuarterTurn av) c k hnormal
  have hratio : c = actualLowerDeterminant O T Q S a b A E t /
      normalDet av (normalQuarterTurn av) := (eq_div_iff hden.ne').mpr hdet.symm
  have hsign : 0 < c ↔ 0 < actualLowerDeterminant O T Q S a b A E t := by
    constructor
    · intro h; rw [hdet]; exact mul_pos h hden
    · intro hn
      by_contra hn'
      have hmul := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn') hden.le
      rw [←hdet] at hmul
      exact (not_lt_of_ge hmul) hn
  refine ⟨hden,c,⟨hc.1,hc.2,hratio,hsign⟩,?_⟩
  intro d hd
  exact hunique d ⟨hd.1,hd.2.1⟩

end Poincare4D.ActualZeroCornerLowerDeterminant
#print axioms Poincare4D.ActualZeroCornerLowerDeterminant.zeroCornerDeterminantTarget_holds
