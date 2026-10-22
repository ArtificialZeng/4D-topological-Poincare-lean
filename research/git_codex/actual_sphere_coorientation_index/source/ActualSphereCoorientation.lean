import NativeSphereCoorientation
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereCoorientationIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
open WholeWhitneyCollar ActualEndpointWhitneyDeterminants ActualEndpointIntersectionCoefficients
open ActualTransverseSphereCornerChart NormalTubeParallelTransversality TransverseSphereIntersections
open OpenEqOnWhitneyCollar ActualMatchedWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
variable {r q : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct q ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall q)

theorem actualNormalReading_injective_of_pair (u : CellBoundary 3)
    (hp : Injective
      ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)).prod
        (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)))) :
    Injective (actualNormalReading O T Q S a u) := by
  let L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u
  let NT : EuclideanSpace ℝ (Fin 4) →L[ℝ] E2 := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)
  let NS : EuclideanSpace ℝ (Fin 4) →L[ℝ] E2 := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)
  have hz : ∀ v, NT (L v)=0 := by
    intro v
    change L v ∈ (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)).ker
    rw [ambientNormal_ker_eq_slice_range]
    exact ⟨v,rfl⟩
  exact second_reading_injective_of_pair L NT NS (normalSlice_derivative_injective O T a u) hp hz

/-- The actual kernel/disjointness proof is local to the two supplied tubes;
it does not use a global IsManifold instance on unrelated points of X. -/
theorem local_paired_normal_injective
    (u v : CellBoundary 3) (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h) :
    Injective ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)).prod
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u))) := by
  let A := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)
  let B := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)
  have hcast : ((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap).comp
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) v)=
      mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) v := by
    apply ContinuousLinearMap.ext
    intro z
    exact equalTangentFiber_apply_model h.symm _
  have hdis : Disjoint A.ker B.ker := by
    dsimp only [A,B]
    rw [ambientNormal_ker_eq_slice_range O T a u,h,
      ambientNormal_ker_eq_slice_range Q S b v]
    have ht' := ht
    unfold MeetTransverseAt at ht'
    rw [hcast] at ht'
    exact ht'.disjoint
  apply (A.prod B).ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  apply Submodule.disjoint_def.mp hdis z
  · exact (congrArg Prod.fst hz : A z=0)
  · exact (congrArg Prod.snd hz : B z=0)

theorem actualSphereCoorientationTarget_holds : actualSphereCoorientationTarget O T Q S a b := by
  intro γ η s t v h ht hγ hη hp hrγ hrη
  exact nativeArcCoorientationTarget_holds γ η s t _ hγ hη hp hrγ hrη
    (actualNormalReading_injective_of_pair O T Q S a (γ s)
      (local_paired_normal_injective O T Q S a b (γ s) v h ht))

/-- Its curve presentation is proved independent below. The coorientation
is the fixed ordered second-tube normal coordinates, not an ambient orientation. -/
def actualCoorientedArcIndex (γ : ℝ → CellBoundary 3) (t : ℝ) : ℤ :=
  integerSign (arcReadingDet (actualNormalReading O T Q S a (γ t)) γ t)

theorem actual_cooriented_index_independent
    (γ η : ℝ → CellBoundary 3) (s t : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γ s) = normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) (γ s) v h)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (hη : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η)
    (hp : γ s = η t) (hrγ : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s))
    (hrη : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t)) :
    actualCoorientedArcIndex O T Q S a η t = actualCoorientedArcIndex O T Q S a γ s := by
  have hh := actualSphereCoorientationTarget_holds O T Q S a b γ η s t v h ht hγ hη hp hrγ hrη
  unfold actualCoorientedArcIndex
  rw [←hp]
  exact hh.2.2.2.2

variable [IsManifold (𝓡∂ 4) ∞ X]
variable {O T Q S a b}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

theorem original_arcReadingDet_eq_endpointDelta
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    arcReadingDet (actualNormalReading O T Q S a (γL t)) γL t = endpointDelta E t := by
  rw [←original_left_reading_eq_delta E t]
  unfold originalLeftDerivative
  rw [readingMatrix_sourcePair_det]
  unfold arcReadingDet actualNormalReading originalSecondNormal
  rw [E.edges.F.left_arc t]
  rfl

/-- Exact original A/E endpoint consumer: any regular arc through the same
sphere point gives the SAME intrinsic cooriented sign as the sealed δ. -/
theorem original_endpoint_index_independent
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (s : ℝ) (hs : s=0 ∨ s=1)
    (η : ℝ → CellBoundary 3) (t : ℝ)
    (hη : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η) (hp : γL s = η t)
    (hrη : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t)) :
    actualCoorientedArcIndex O T Q S a η t = integerSign (endpointDelta E s) := by
  have htime : s ∈ Icc (0:ℝ) 1 := by rcases hs with rfl | rfl <;> constructor <;> norm_num
  have hpair := original_paired_normals_injective E s hs
  unfold originalFirstNormal originalSecondNormal at hpair
  rw [←E.edges.F.left_arc s] at hpair
  have hh := nativeArcCoorientationTarget_holds γL η s t
    (actualNormalReading O T Q S a (γL s))
    (local_ribbon_curve_smooth E.edges.F.P) hη hp (local_left_gamma_regular E s htime) hrη
    (actualNormalReading_injective_of_pair O T Q S a (γL s) hpair)
  unfold actualCoorientedArcIndex
  rw [←hp,hh.2.2.2.2,original_arcReadingDet_eq_endpointDelta E s]

end Poincare4D.ActualSphereCoorientationIndex
