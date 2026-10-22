import NormalIntersectionAlgebra

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointIntersectionCoefficients
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualEndpointWhitneyDeterminants


open ActualIntersectionSign (localSign_eq_one_or_neg_one)

/-- The coefficient map of a genuine independent native pair is injective. -/
theorem sourcePair_injective {v w : E2} (hi : LinearIndependent ℝ ![v,w]) :
    Injective (sourcePair v w) := by
  intro x y he
  have hz : sourcePair v w (x-y)=0 := by rw [map_sub,he,sub_self]
  change (x-y) 0 • v + (x-y) 1 • w = 0 at hz
  have hc := LinearIndependent.pair_iff.mp hi _ _ hz
  have hh : x-y=0 := by
    ext i
    fin_cases i
    · exact hc.1
    · exact hc.2
  exact sub_eq_zero.mp hh

/-- The literal 2x2 normal reading of the actual ordered basis. -/
theorem readingMatrix_sourcePair (N : E4 →L[ℝ] E2) (D : E2 →L[ℝ] E4) (v w : E2) :
    readingMatrix N (D.comp (sourcePair v w)) =
      !![N (D v) 0,N (D w) 0;N (D v) 1,N (D w) 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [readingMatrix,LinearMap.toMatrix'_apply,sourcePair]

theorem readingMatrix_sourcePair_det (N : E4 →L[ℝ] E2) (D : E2 →L[ℝ] E4) (v w : E2) :
    (readingMatrix N (D.comp (sourcePair v w))).det = normalDet (N (D v)) (N (D w)) := by
  rw [readingMatrix_sourcePair,Matrix.det_fin_two]
  simp [normalDet]
  ring

attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}


/-- Smoothness is local to the actual Hausdorff tube. Its T2 structure follows
from the given diffeomorphism, so no global Hausdorff assumption is added. -/
theorem local_ribbon_curve_smooth {γ : ℝ → CellBoundary 3} {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ := by
  let : T2Space O := T.toHomeomorph.t2Space
  let axis : ℝ → normalRibbonStrip P.width := fun t =>
    ⟨(0,t),⟨by constructor <;> linarith [P.width_pos],trivial⟩⟩
  have hi : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ axis := by
    apply (ContMDiff.subtypeVal_comp_iff (normalRibbonStrip P.width) axis).mp
    exact (contDiff_const.prodMk contDiff_id).contMDiff
  have hh := contMDiff_snd.comp (T.symm.contMDiff.comp (P.smooth.comp hi))
  have he : (fun t => (T.symm (P.map (axis t))).2) = γ :=
    funext (fun t => P.base_eq (axis t))
  exact he ▸ hh

theorem local_left_gamma_regular (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t) := by
  have hγ := local_ribbon_curve_smooth E.edges.F.P
  have hr := A.arcs.left_regular t ht
  have heq : A.arcs.leftExtension = normalSlice O T a ∘ γL :=
    (funext E.edges.F.left_arc).symm
  rw [heq,mfderiv_comp t ((normalSlice_smooth O T a).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))] at hr
  intro v w hvw
  exact hr (congrArg (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)) hvw)

theorem local_left_arc_velocity (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1) =
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1 := by
  have hγ := local_ribbon_curve_smooth E.edges.F.P
  have heq : normalSlice O T a ∘ γL = A.arcs.leftExtension := funext E.edges.F.left_arc
  have hc := mfderiv_comp t ((normalSlice_smooth O T a).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [heq] at hc
  exact (DFunLike.congr_fun hc 1).symm

/-- The SAME selected right sphere curve inherits rank only on [0,1]. -/
theorem same_original_right_gamma_regular (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γR t) := by
  have hγ := local_ribbon_curve_smooth E.edges.F.V
  have hr := A.arcs.right_regular t ht
  have heq : A.arcs.rightExtension = normalSlice Q S b ∘ γR :=
    (funext E.edges.F.right_arc).symm
  rw [heq,mfderiv_comp t ((normalSlice_smooth Q S b).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))] at hr
  intro v w hvw
  exact hr (congrArg (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) (γR t)) hvw)

theorem original_derivatives_injective (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Injective (originalLeftDerivative E t) ∧ Injective (originalRightDerivative E t) := by
  constructor
  · exact (normalSlice_derivative_injective O T a (γL t)).comp
      (sourcePair_injective (CanonicalSphereArcNormal.canonicalNativeNormal_independent γL
        (local_ribbon_curve_smooth E.edges.F.P) (local_left_gamma_regular E t ht)))
  · exact (normalSlice_derivative_injective Q S b (γR t)).comp
      (sourcePair_injective (CanonicalSphereArcNormal.canonicalNativeNormal_independent γR
        (local_ribbon_curve_smooth E.edges.F.V) (same_original_right_gamma_regular E t ht)))

/-- True original meetings, before identifying any tangent-model vectors. -/
theorem original_endpoint_meeting (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) : normalSlice O T a (γL t) = normalSlice Q S b (γR t) := by
  rw [E.edges.F.left_arc t,E.edges.F.right_arc t]
  rcases ht with rfl | rfl
  · exact A.left_zero.trans (A.meet₀.trans A.right_zero.symm)
  · exact A.left_one.trans (A.meet₁.trans A.right_one.symm)

theorem original_normal_annihilation (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) :
    (∀ v, originalFirstNormal E t (originalLeftDerivative E t v)=0) ∧
    (∀ v, originalSecondNormal E t (originalRightDerivative E t v)=0) := by
  constructor
  · intro v
    unfold originalFirstNormal originalLeftDerivative
    rw [←E.edges.F.left_arc t]
    change _ ∈ (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a (γL t))).ker
    rw [ambientNormal_ker_eq_slice_range]
    exact ⟨_,rfl⟩
  · intro v
    have he : A.arcs.leftExtension t = normalSlice Q S b (γR t) :=
      (E.edges.F.left_arc t).symm.trans (original_endpoint_meeting E t ht)
    unfold originalSecondNormal originalRightDerivative
    rw [he]
    change _ ∈ (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice Q S b (γR t))).ker
    rw [ambientNormal_ker_eq_slice_range]
    exact ⟨_,rfl⟩

theorem original_paired_normals_injective (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) :
    Injective ((originalFirstNormal E t).prod (originalSecondNormal E t)) := by
  unfold originalFirstNormal originalSecondNormal
  rcases ht with rfl | rfl
  · rw [A.left_zero]
    exact paired_normal_linear_injective O T Q S a b A.u₀ A.v₀ A.meet₀ A.transverse₀
  · rw [A.left_one]
    exact paired_normal_linear_injective O T Q S a b A.u₁ A.v₁ A.meet₁ A.transverse₁

/-- The computed NS block determinant is EXACTLY the previously frozen
forward endpoint determinant, with its original canonical cross normalization. -/
theorem original_left_reading_eq_delta (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    (readingMatrix (originalSecondNormal E t) (originalLeftDerivative E t)).det = endpointDelta E t := by
  unfold originalLeftDerivative
  rw [readingMatrix_sourcePair_det]
  erw [local_left_arc_velocity E t]
  rfl

/-- Full original endpoint producer: actual transversality supplies all
nonzero factors, while their computed signs remain explicit. -/
theorem originalEndpointIntersectionTarget_holds :
    originalEndpointIntersectionTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E t ht
  have htime : t ∈ Icc (0:ℝ) 1 := by rcases ht with rfl | rfl <;> constructor <;> norm_num
  have hi := original_derivatives_injective E t htime
  have hn := original_normal_annihilation E t ht
  have hf := normalIntersectionFactorizationTarget_holds
    (originalLeftDerivative E t) (originalRightDerivative E t)
    (originalFirstNormal E t) (originalSecondNormal E t)
    hi.1 hi.2 (original_paired_normals_injective E t ht) hn.1 hn.2
  have he := original_left_reading_eq_delta E t
  refine ⟨original_endpoint_meeting E t ht,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.2.1,he,?_,?_,?_⟩
  · exact hf.2.1.trans (congrArg ((readingMatrix (originalFirstNormal E t) (originalRightDerivative E t)).det * ·) he)
  · have hs := hf.2.2.2.2.2.2
    rw [he] at hs
    exact hs
  · exact localSign_eq_one_or_neg_one _ _ hf.2.2.2.2.2.1

end Poincare4D.ActualEndpointIntersectionCoefficients
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.originalEndpointIntersectionTarget_holds
