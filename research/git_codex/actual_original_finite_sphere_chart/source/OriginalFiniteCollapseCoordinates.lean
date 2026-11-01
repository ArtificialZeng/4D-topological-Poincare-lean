import OriginalFiniteSphereChart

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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] {s : ℝ}
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (e : OnePoint (NormalBall s) ≃ₜ Sphere) (b₀ : NormalBall s)

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- SAME e cancels on the entire original physical tube, not just a selected intersection point. -/
theorem finite_chart_collapse_on_tube (x : X) (hx : x∈Q) :
    actualFiniteSphereChart e b₀ (e (normalTubeCollapse Q S x))=ambientNormal Q S x := by
  let w := S.symm ⟨x,hx⟩
  have hw : (S w).val=x := congrArg Subtype.val (S.apply_symm_apply ⟨x,hx⟩)
  calc
    _ = w.1.val := by rw [←hw,normalTubeCollapse_apply,actualFiniteSphereChart_value]
    _ = _ := (ambientNormal_apply Q S ⟨x,hx⟩).symm

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Real original open-germ equality; no smoothness of the arbitrary topological e is assumed. -/
theorem finite_chart_collapse_germ (x : X) (hx : x∈Q) :
    (fun z=>actualFiniteSphereChart e b₀ (e (normalTubeCollapse Q S z))) =ᶠ[𝓝 x]
      ambientNormal Q S :=
  Filter.eventuallyEq_of_mem (Q.isOpen.mem_nhds hx) (finite_chart_collapse_on_tube Q S e b₀)

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The actual finite chart of the same global collapse has the actual original ambient normal jet. -/
theorem finite_chart_collapse_actual_jet (x : X) (hx : x∈Q) :
    ContMDiffAt JFour 𝓘(ℝ,E) ∞
      (fun z=>actualFiniteSphereChart e b₀ (e (normalTubeCollapse Q S z))) x ∧
    mfderiv JFour 𝓘(ℝ,E) (fun z=>actualFiniteSphereChart e b₀ (e (normalTubeCollapse Q S z))) x=
      mfderiv JFour 𝓘(ℝ,E) (ambientNormal Q S) x := by
  have h := finite_chart_collapse_germ Q S e b₀ x hx
  exact ⟨(ambientNormal_smoothAt Q S hx).congr_of_eventuallyEq h,h.mfderiv_eq⟩

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.finite_chart_collapse_actual_jet
