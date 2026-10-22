import LowerWhitneyFinal
import LowerCornerReadings

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- The specified canonical sphere-cross field's actual native quotient class.
The domain proof limits its use to the original physical lower edge. -/
def canonicalLowerClass (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
      (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range :=
  Submodule.Quotient.mk (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (W.collar.map (diam t))
    (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))

def zeroCornerLowerClass (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : t < E.edges.F.width/8) :
    TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
      (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range :=
  let htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
    ⟨by linarith [ht.1,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
  Submodule.Quotient.mk (tangentSpaceCast (𝓡∂ 4) (E.edges.F.C₀.map (t,0)) (W.collar.map (diam t))
    (actualNormalVector O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension A.arcs.rightExtension
      E.edges.F.C₀.map E.edges.F.C₀.patch
        ⟨(t,0),zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1))

theorem canonical_lower_class_ne_zero (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : canonicalLowerClass W t ht ≠ 0 := by
  have hγ := actual_ribbon_curve_smooth E.edges.F.P
  have hreg := same_original_left_gamma_regular A E
  have htrans : ∀ q ∈ Icc (0:ℝ) 1,
      CanonicalSphereArcNormal.canonicalNativeNormal γL q ∉
        ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL q 1) := by
    intro q hq
    exact not_mem_span_of_pair_independent _ _
      (CanonicalSphereArcNormal.canonicalNativeNormal_independent γL hγ (hreg q hq))
  exact actual_whole_lower_class_of_transverse_sphere_field A E W _ htrans ht

/-- A real, unique, NONZERO comparison coefficient with the original corner
column. Its sign is NOT assumed positive, and no whole-circle gluing is
inferred from its existence. -/
theorem actual_zero_corner_lower_coefficient (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : t < E.edges.F.width/8) :
    ∃! c : ℝ, c ≠ 0 ∧ canonicalLowerClass W t ht = c • zeroCornerLowerClass W t ht hsmall := by
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,E.edges.F.width_pos]
  let z : {z : WholeWhitneyCollar.Plane // z ∈ openSquare E.edges.F.C₀.radius} :=
    ⟨(t,0),zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime⟩
  let v : VFour := actualNormalVector O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z 1
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have htC : |t| ≤ E.edges.F.C₀.radius := by
    rw [abs_of_pos ht.1]
    linarith [E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.width_pos]
  have hbase : E.edges.F.C₀.map (t,0) = normalSlice O T a (γL t) :=
    (E.edges.F.C₀.patch.first_edge t htC).trans (E.edges.F.left_arc t).symm
  have hvS : v ∈ originalSheetTangent O T a (γL t) := by
    change v ∈ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)).range
    rw [←ambientNormal_ker_eq_slice_range O T a (γL t)]
    change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a (γL t)) v = 0
    rw [←hbase]
    exact actual_corner_column_one_first_normal O T Q S a b E.edges.F.C₀.chart
      A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z
  let L := quotientSheetImage (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t))
    (originalSheetTangent O T a (γL t))
  have hvL : zeroCornerLowerClass W t ht hsmall ∈ L := ⟨v,hvS,rfl⟩
  have hv0 : zeroCornerLowerClass W t ht hsmall ≠ 0 :=
    actual_whole_zero_lower_corner_class O T Q S a b A E W ht hsmall
  have hw0 := canonical_lower_class_ne_zero W t ht
  have hwL : canonicalLowerClass W t ht ∈ L :=
    ⟨lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t,
      ⟨CanonicalSphereArcNormal.canonicalNativeNormal γL t,rfl⟩,rfl⟩
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  have hdim : Module.finrank ℝ L = 1 := (actual_whole_open_edge_lines_of_germs W hG ht).1.2
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim hvL hv0
  rw [hspan] at hwL
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hwL
  have hc0 : c ≠ 0 := by
    intro he
    apply hw0
    rw [←hc,he,zero_smul]
  refine ⟨c,⟨hc0,hc.symm⟩,?_⟩
  intro d hd
  exact (smul_left_injective ℝ hv0) (hd.2.symm.trans hc.symm)

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actual_zero_corner_lower_coefficient
