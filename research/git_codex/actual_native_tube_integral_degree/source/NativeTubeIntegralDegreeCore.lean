import CanonicalIntegralDegree

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeIntegralDegree
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart ActualWhitneyMeetingEndpointSignComparison
open ActualOriginalNormalTubeCollapse ActualOriginalHomologicalIncidence
open ActualSphereHomologyOutwardComparison
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- A genuine target homeomorphism has a genuine inverse on ordinary
integral homology. The injectivity/zero consequence is proved internally from
the ACTUAL composition equations, never taken as an input. -/
theorem integral_homeomorph_map_zero_iff
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X≃ₜY) (n : ℕ) (c : integralSingularHomology n X) :
    integralSingularHomologyMap n (⟨e,e.continuous⟩ : C(X,Y)) c=0 ↔ c=0 := by
  let ef : C(X,Y):=⟨e,e.continuous⟩
  let ei : C(Y,X):=⟨e.symm,e.symm.continuous⟩
  have hc : ei.comp ef=ContinuousMap.id X := by
    ext x
    exact e.symm_apply_apply x
  have hm : (integralSingularHomologyMap n ei).comp
      (integralSingularHomologyMap n ef)=LinearMap.id := by
    calc
      _=integralSingularHomologyMap n (ei.comp ef) := (integralSingularHomologyMap_comp n ef ei).symm
      _=LinearMap.id := by rw [hc,integralSingularHomologyMap_id]
  constructor
  · intro hz
    calc
      c=integralSingularHomologyMap n ei (integralSingularHomologyMap n ef c) :=
        (LinearMap.congr_fun hm c).symm
      _=integralSingularHomologyMap n ei 0 := congrArg (integralSingularHomologyMap n ei) hz
      _=0 := map_zero _
  · intro hz
    rw [hz,map_zero]

/-- The degree is exactly the ordinary integral action of the SAME actual
sphere collapse, not a separately selected generator or read. -/
theorem native_tube_integral_degree_action
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {s : ℝ} (Q : Opens X)
    (d : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s)≃ₜCleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)) :
    integralSingularHomologyMap 2 (collapsedSphereMap Q d e f) integralCanonicalSphereClass=
      tubeIncidenceDegree Q d e f • integralCanonicalSphereClass :=
  canonical_integral_sphere_degree_action (collapsedSphereMap Q d e f)

/-- Zero after ANY genuine target homeomorphism iff the intrinsic reduced
native degree is zero. The SAME actual f and collapse are used throughout. -/
theorem native_tube_integral_degree_zero
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {s : ℝ} (Q : Opens X)
    (d : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s)≃ₜCleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X))
    (Y : Type) [TopologicalSpace Y] (eY : OnePoint (NormalBall s)≃ₜY) :
    integralSingularHomologyMap 2 (tubeReadToTarget Q d eY f) integralCanonicalSphereClass=0 ↔
      tubeIncidenceDegree Q d e f=0 := by
  let k : Y≃ₜCleanSphereArcs.SphereTwo:=eY.symm.trans e
  let kc : C(Y,CleanSphereArcs.SphereTwo):=⟨k,k.continuous⟩
  let g := tubeReadToTarget Q d eY f
  have hkg : kc.comp g=collapsedSphereMap Q d e f := by
    apply ContinuousMap.ext
    intro z
    change e (eY.symm (eY (normalTubeCollapse Q d (f z))))=e (normalTubeCollapse Q d (f z))
    rw [eY.symm_apply_apply]
  have hz:=integral_homeomorph_map_zero_iff k 2
    (integralSingularHomologyMap 2 g integralCanonicalSphereClass)
  calc
    (integralSingularHomologyMap 2 g integralCanonicalSphereClass=0) ↔
      integralSingularHomologyMap 2 kc
        (integralSingularHomologyMap 2 g integralCanonicalSphereClass)=0 := hz.symm
    _ ↔ integralSingularHomologyMap 2 (kc.comp g) integralCanonicalSphereClass=0 := by
      rw [integralSingularHomologyMap_comp,LinearMap.comp_apply]
    _ ↔ integralSingularHomologyMap 2 (collapsedSphereMap Q d e f) integralCanonicalSphereClass=0 := by rw [hkg]
    _ ↔ tubeIncidenceDegree Q d e f=0 := canonical_integral_sphere_degree_zero (collapsedSphereMap Q d e f)

/-- Whole frozen real-tube and arbitrary-target consumer. -/
theorem nativeTubeIntegralDegreeTarget_holds : nativeTubeIntegralDegreeTarget := by
  intro X _ _ _ _ s Q d e f
  exact ⟨native_tube_integral_degree_action Q d e f,fun Y _ eY=>
    native_tube_integral_degree_zero Q d e f Y eY⟩

#print axioms integral_homeomorph_map_zero_iff
#print axioms native_tube_integral_degree_action
#print axioms native_tube_integral_degree_zero
#print axioms nativeTubeIntegralDegreeTarget_holds
end Poincare4D.ActualNativeTubeIntegralDegree
