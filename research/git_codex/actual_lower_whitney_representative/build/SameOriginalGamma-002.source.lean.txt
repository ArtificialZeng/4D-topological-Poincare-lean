import LowerWhitneyRepresentativeTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- Recover smoothness of the SAME selected sphere curve from its literal
old middle ribbon, without choosing a different source lift. -/
theorem actual_ribbon_curve_smooth {γ : ℝ → CellBoundary 3} {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ := by
  let axis : ℝ → normalRibbonStrip P.width := fun t =>
    ⟨(0,t),⟨by constructor <;> linarith [P.width_pos],trivial⟩⟩
  have hi : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ axis := by
    apply (ContMDiff.subtypeVal_comp_iff (normalRibbonStrip P.width) axis).mp
    exact (contDiff_const.prodMk contDiff_id).contMDiff
  have hh := contMDiff_snd.comp (T.symm.contMDiff.comp (P.smooth.comp hi))
  have he : (fun t => (T.symm (P.map (axis t))).2) = γ :=
    funext (fun t => P.base_eq (axis t))
  exact he ▸ hh

/-- Only closed-interval regularity is derived, exactly as supplied by the
original weak raw arc record. No all-real immersion assumption is used. -/
theorem same_original_left_gamma_regular
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∀ t ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t) := by
  have hγ := actual_ribbon_curve_smooth E.edges.F.P
  intro t ht
  have hr := A.arcs.left_regular t ht
  have heq : A.arcs.leftExtension = normalSlice O T a ∘ γL :=
    (funext E.edges.F.left_arc).symm
  rw [heq,mfderiv_comp t ((normalSlice_smooth O T a).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))] at hr
  intro v w hvw
  exact hr (congrArg (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)) hvw)

/-- The actual source velocity pushes to the literal ORIGINAL old arc
velocity at the same physical base point. -/
theorem same_original_left_arc_velocity
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1) =
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1 := by
  have hγ := actual_ribbon_curve_smooth E.edges.F.P
  have heq : normalSlice O T a ∘ γL = A.arcs.leftExtension := funext E.edges.F.left_arc
  have hc := mfderiv_comp t ((normalSlice_smooth O T a).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [heq] at hc
  exact (DFunLike.congr_fun hc 1).symm

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.same_original_left_gamma_regular
