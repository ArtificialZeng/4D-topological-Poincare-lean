import OriginalFiniteTargetChartCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree DifferentialGeometry.Topology
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem actual_original_finite_target_chart : originalFiniteTargetChartTarget := originalFiniteTargetChartTarget_holds

theorem actual_original_finite_target_chart_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ Sphere) (_b₀ : NormalBall s),
    ∃ (d : OpenPartialHomeomorph Sphere E)
      (hds : d.source=range (fun v : NormalBall s=>e (v : OnePoint (NormalBall s)))),
      d.target=range (Subtype.val : NormalBall s→E) ∧
      (∀ v : NormalBall s,d (e (v : OnePoint (NormalBall s)))=v.val) ∧
      (∀ (x : X) (hx : x∈Q),
        let H := fun z=>d (e (normalTubeCollapse Q S z))
        H x=ambientNormal Q S x ∧ H =ᶠ[𝓝 x] ambientNormal Q S ∧
        ContMDiffAt JFour 𝓘(ℝ,E) ∞ H x ∧
        mfderiv JFour 𝓘(ℝ,E) H x=mfderiv JFour 𝓘(ℝ,E) (ambientNormal Q S) x) ∧
      ∀ (f : C(Sphere,X)) (v : NormalBall s)
        (hf : {z | f z∈range (sliceMap Q S v)}.Finite)
        (p : {z | f z∈range (sliceMap Q S v)})
        (c : OpenPartialHomeomorph Sphere E) (hc : p.val∈c.source),
        let n := fun z=>ambientNormal Q S (f (c.symm z))-v.val
        ∃ hi : isolatedZero n (c p.val),
          actualTubeSourceIndex Q S e f v hf p=
            sphereChartFactor c p.val hc *
              sphereChartFactor d (e (v : OnePoint (NormalBall s)))
                (by rw [hds]; exact ⟨v,rfl⟩) *
              euclideanLocalDegree n (c p.val) hi ∧
          ∀ (_hn : DifferentiableAt ℝ n (c p.val)),
            LinearMap.det (fderiv ℝ n (c p.val)).toLinearMap≠0 →
            actualTubeSourceIndex Q S e f v hf p=
              sphereChartFactor c p.val hc *
                sphereChartFactor d (e (v : OnePoint (NormalBall s)))
                  (by rw [hds]; exact ⟨v,rfl⟩) *
                (SignType.sign (LinearMap.det (fderiv ℝ n (c p.val)).toLinearMap) : ℤ)
 := originalFiniteTargetChartTarget_holds

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.actual_original_finite_target_chart
