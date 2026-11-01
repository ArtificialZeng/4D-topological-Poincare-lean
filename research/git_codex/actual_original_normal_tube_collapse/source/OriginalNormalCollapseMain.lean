import OriginalCollapseSphereConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalNormalTubeCollapse
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison

theorem originalNormalTubeCollapseTarget_holds : originalNormalTubeCollapseTarget := by
  intro X _ _ _ _ s Q S
  refine ⟨normalTubeCollapse_continuous Q S,normalTubeCollapse_apply Q S,
    normalTubeCollapse_infty_iff Q S,?_⟩
  intro b
  refine ⟨normalTubeCollapse_fibre Q S b,?_,original_collapsed_sphere_consumer Q S b⟩
  intro x hx
  have hj := normalCollapseRead_actual_jet Q S b x hx
  exact ⟨normalCollapseRead_germ Q S b x hx,hj.1,hj.2⟩

/-- Entire frozen original geometric map target, with no chosen successful extension input. -/
theorem actual_original_normal_tube_collapse : originalNormalTubeCollapseTarget :=
  originalNormalTubeCollapseTarget_holds

/-- Expanded complete original consumer, separately checked against the frozen raw body. -/
theorem actual_original_normal_tube_collapse_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q),
    Continuous (normalTubeCollapse Q S) ∧
    (∀ w : NormalSphereProduct s,normalTubeCollapse Q S (S w).val=(w.1 : OnePoint (NormalBall s))) ∧
    (∀ x : X,normalTubeCollapse Q S x=OnePoint.infty ↔ x∉Q) ∧
    ∀ b : NormalBall s,
      (normalTubeCollapse Q S ⁻¹' {(b : OnePoint (NormalBall s))}=range (normalSlice Q S b)) ∧
      (∀ (x : X),x∈Q →
        normalCollapseRead Q S b =ᶠ[𝓝 x] ambientNormal Q S ∧
        ContMDiffAt JFour 𝓘(ℝ,E2) ∞ (normalCollapseRead Q S b) x ∧
        mfderiv JFour 𝓘(ℝ,E2) (normalCollapseRead Q S b) x=
          mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) x) ∧
      ∃ e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo,
        ∀ f : C(CleanSphereArcs.SphereTwo,X),
        ∃ (F : C(CleanSphereArcs.SphereTwo,OnePoint (NormalBall s)))
          (G : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo)),
          (∀ z,F z=normalTubeCollapse Q S (f z)) ∧
          (∀ z,G z=e (F z)) ∧
          G ⁻¹' {e (b : OnePoint (NormalBall s))}=
            {z | f z∈range (sliceMap Q S b)} ∧
          range f ∩ range (sliceMap Q S b)=
            f '' (G ⁻¹' {e (b : OnePoint (NormalBall s))}) := actual_original_normal_tube_collapse

end Poincare4D.ActualOriginalNormalTubeCollapse
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.actual_original_normal_tube_collapse
