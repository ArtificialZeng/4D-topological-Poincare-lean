import FixedSphereChartGeneratorCore
import NativeTubeRoleLocalHomology
import NativeTubeWholeOrientationMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeUniformLocalThom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign ActualSheetCoefficients
open ActualSphereHomologyOutwardComparison ActualSphereChartLocalIndex
open ActualOriginalFiniteSphereChart ActualMorseSphereNormalFraming TransverseSphereIntersections
open ActualSphereFiniteLocalDegree ActualNativeTubeRoleSymmetry ActualNativeTubeRoleCoefficient
open ActualNativeTubeWholeOrientation
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

/-- The basepoint in the finite chart provides only a proof of nonemptiness.
The SAME actual finite chart is retained for every normal parameter. -/
theorem actual_finite_chart_same {s : ℝ}
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo) (b b₀ : NormalBall s) :
    actualFiniteSphereChart e b = actualFiniteSphereChart e b₀ := rfl

/-- The actual fixed-e chart reads the canonical sphere local generator with
ONE unit BEFORE ALL genuine normal parameters. -/
theorem actual_finite_chart_uniform_generator (s : ℝ) (hs : 0<s)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo) :
    ∃ δ : ℤ,(δ=1 ∨ δ= -1) ∧
      ∀ (b : NormalBall s) (hb : e (b : OnePoint (NormalBall s)) ∈
          (actualFiniteSphereChart e b).source),
        sphereChartFactor (actualFiniteSphereChart e b)
          (e (b : OnePoint (NormalBall s))) hb = δ := by
  let : PreconnectedSpace (NormalBall s) := actual_normal_ball_preconnected s
  let b₀ : NormalBall s := ⟨0,by simpa only [norm_zero] using hs⟩
  let d := actualFiniteSphereChart e b₀
  have hb (b : NormalBall s) : e (b : OnePoint (NormalBall s)) ∈ d.source := by
    rw [actualFiniteSphereChart_source]
    exact ⟨b,rfl⟩
  let f : NormalBall s → d.source := fun b => ⟨e (b : OnePoint (NormalBall s)),hb b⟩
  have hf : Continuous f := (e.continuous.comp OnePoint.continuous_coe).subtype_mk _
  have hlocal := (fixedSphereChartGeneratorTarget_holds d).comp_continuous hf
  refine ⟨sphereChartFactor d (e (b₀ : OnePoint (NormalBall s))) (hb b₀),
    sphereChartFactor_unit d _ (hb b₀),?_⟩
  intro b hB
  have h : sphereChartFactor d (e (b : OnePoint (NormalBall s))) (hb b) =
      sphereChartFactor d (e (b₀ : OnePoint (NormalBall s))) (hb b₀) :=
    hlocal.apply_eq_of_preconnectedSpace b b₀
  simpa only [actual_finite_chart_same e b b₀] using h

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ} (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)

/-- Actual local-homology calibration, chosen once BEFORE ALL source tubes,
normal parameters, full finite fibres and transverse physical meetings. -/
theorem actual_native_local_homology_uniform_unit (hs : 0<s)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo) :
    ∃ μ : ℤ,(μ=1 ∨ μ= -1) ∧
      ∀ (r : ℝ) (O : Opens X)
        (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
        (a : NormalBall r) (b : NormalBall s) (u v : CellBoundary 3)
        (hf : (nativeHits O T Q S a b).Finite)
        (h : normalSlice O T a u = normalSlice Q S b v)
        (_ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h),
        actualTubeSourceIndex Q S e (sliceMap O T a) b hf
          ⟨sourceSphere u,⟨sourceSphere v,(sourceMeeting u v h).symm⟩⟩ =
          μ*nativeNormalDetIndex O T Q S a b u v := by
  obtain ⟨_hout,κ,hκ,hκall⟩ := sphereOutwardConventionTarget_holds
  obtain ⟨δ,hδ,hδall⟩ := actual_finite_chart_uniform_generator s hs e
  let μ := κ*δ
  have hμ : μ=1 ∨ μ= -1 := by
    rcases hκ with hκ|hκ <;> rcases hδ with hδ|hδ <;> norm_num [μ,hκ,hδ]
  refine ⟨μ,hμ,?_⟩
  intro r O T a b u v hf h ht
  let p : nativeHits O T Q S a b :=
    ⟨sourceSphere u,⟨sourceSphere v,(sourceMeeting u v h).symm⟩⟩
  let c := chartAt ActualSphereChartLocalIndex.E (sourceSphere u)
  obtain ⟨_hi,_hdegree,hsign⟩ :=
    (originalFiniteTargetChart_canonical X s Q S e b).2.2.2
      (sliceMap O T a) b hf p c (mem_chart_source ActualSphereChartLocalIndex.E p.val)
  have hreg := originalTransverseNormalTarget_holds X r s O T Q S a b u v h ht
  have hsign' := hsign hreg.1 hreg.2.2
  change actualTubeSourceIndex Q S e (sliceMap O T a) b hf p = _
  rw [hsign',hκall (sourceSphere u) (sourceSphere u)
    (mem_chart_source ActualSphereChartLocalIndex.E (sourceSphere u)),hδall b]
  dsimp only [μ,nativeNormalDetIndex]
  rw [actual_source_matrix_det_eq,actual_native_reading_eq_fderiv O T Q S a b u v h]
  unfold integerSign
  ring

#print axioms actual_finite_chart_uniform_generator
#print axioms actual_native_local_homology_uniform_unit
end Poincare4D.ActualNativeTubeUniformLocalThom
