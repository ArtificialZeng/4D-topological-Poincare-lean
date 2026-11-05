import NativeTubeRoleReadCoefficientTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleReadCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ActualSphereHomologyOutwardComparison
open ActualNativeTubeRoleCoefficient ActualNativeTubeIntegralDegree
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- A genuine homeomorphism induces an actual bijection on ordinary integral
homology, proved through BOTH literal composition identities and actual inverses. -/
theorem integral_homeomorph_map_bijective
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (n : ℕ) :
    Function.Bijective (integralSingularHomologyMap n (⟨e,e.continuous⟩ : C(A,B))) := by
  let ef : C(A,B) := ⟨e,e.continuous⟩
  let ei : C(B,A) := ⟨e.symm,e.symm.continuous⟩
  have hleft : ei.comp ef = ContinuousMap.id A := by
    ext a
    exact e.symm_apply_apply a
  have hright : ef.comp ei = ContinuousMap.id B := by
    ext b
    exact e.apply_symm_apply b
  have hl : (integralSingularHomologyMap n ei).comp
      (integralSingularHomologyMap n ef) = LinearMap.id := by
    calc
      _ = integralSingularHomologyMap n (ei.comp ef) :=
        (integralSingularHomologyMap_comp n ef ei).symm
      _ = LinearMap.id := by rw [hleft,integralSingularHomologyMap_id]
  have hr : (integralSingularHomologyMap n ef).comp
      (integralSingularHomologyMap n ei) = LinearMap.id := by
    calc
      _ = integralSingularHomologyMap n (ef.comp ei) :=
        (integralSingularHomologyMap_comp n ei ef).symm
      _ = LinearMap.id := by rw [hright,integralSingularHomologyMap_id]
  constructor
  · intro a b hab
    calc
      a = integralSingularHomologyMap n ei (integralSingularHomologyMap n ef a) :=
        (LinearMap.congr_fun hl a).symm
      _ = integralSingularHomologyMap n ei (integralSingularHomologyMap n ef b) :=
        congrArg (integralSingularHomologyMap n ei) hab
      _ = b := LinearMap.congr_fun hl b
  · intro b
    exact ⟨integralSingularHomologyMap n ei b,LinearMap.congr_fun hr b⟩

/-- The ACTUAL transported canonical class generates the whole target H2
bijectively. Neither generator nor isomorphism success is an input. -/
theorem target_canonical_sphere_primitive {r : ℝ} {Y : Type} [TopologicalSpace Y]
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eY : OnePoint (NormalBall r) ≃ₜ Y) :
    Function.Bijective (fun k : ℤ => k • targetCanonicalSphereClass eT eY) := by
  have h := (integral_homeomorph_map_bijective (eT.symm.trans eY) 2).comp
    integral_canonical_sphere_primitive
  simpa only [Function.comp_def,map_zsmul,targetCanonicalSphereClass] using h

/-- Full ordinary class after the SAME actual whole collapse and ANY target
homeomorphism, transported from the genuine canonical degree action. -/
theorem tube_read_target_full_value
    {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    [TopologicalSpace Y] {r : ℝ}
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eY : OnePoint (NormalBall r) ≃ₜ Y) (f : C(CleanSphereArcs.SphereTwo,X)) :
    integralSingularHomologyMap 2 (tubeReadToTarget O T eY f) integralCanonicalSphereClass =
      tubeIncidenceDegree O T eT f • targetCanonicalSphereClass eT eY := by
  let k := eT.symm.trans eY
  let kc : C(CleanSphereArcs.SphereTwo,Y) := ⟨k,k.continuous⟩
  have hc : kc.comp (collapsedSphereMap O T eT f) = tubeReadToTarget O T eY f := by
    apply ContinuousMap.ext
    intro z
    change eY (eT.symm (eT (normalTubeCollapse O T (f z)))) =
      eY (normalTubeCollapse O T (f z))
    rw [eT.symm_apply_apply]
  have ha := (actual_native_tube_integral_degree X r O T eT f).1
  calc
    _ = integralSingularHomologyMap 2 (kc.comp (collapsedSphereMap O T eT f))
        integralCanonicalSphereClass := by rw [hc]
    _ = integralSingularHomologyMap 2 kc
        (integralSingularHomologyMap 2 (collapsedSphereMap O T eT f) integralCanonicalSphereClass) := by
      rw [integralSingularHomologyMap_comp,LinearMap.comp_apply]
    _ = integralSingularHomologyMap 2 kc
        (tubeIncidenceDegree O T eT f • integralCanonicalSphereClass) :=
      congrArg (integralSingularHomologyMap 2 kc) ha
    _ = tubeIncidenceDegree O T eT f • targetCanonicalSphereClass eT eY := by
      rw [map_zsmul]
      rfl

/-- ONE actual role unit before every target and every pair of normals.
Its square-one identity is derived from the genuine global producer output. -/
theorem nativeTubeRoleReadCoefficientTarget_holds : nativeTubeRoleReadCoefficientTarget := by
  intro X _ _ _ _ oX r s hr hs O T Q S eS
  let eT := normalDiskOnePointSphere r hr
  obtain ⟨u,hu,hrole⟩ :=
    actual_native_tube_role_coefficient X oX r s hr hs O T Q S eT eS
  have hu2 : u*u=1 := by
    rcases hu with h|h <;> rw [h] <;> norm_num
  refine ⟨eT,rfl,u,hu,hrole,?_⟩
  intro Y _ eY
  refine ⟨target_canonical_sphere_primitive eT eY,?_⟩
  intro a b
  have hrev : tubeIncidenceDegree O T eT (sliceMap Q S b) =
      u*tubeIncidenceDegree Q S eS (sliceMap O T a) := by
    rw [hrole a b,←mul_assoc,hu2,one_mul]
  have hv := tube_read_target_full_value O T eT eY (sliceMap Q S b)
  rw [hrev] at hv
  exact hv

#print axioms integral_homeomorph_map_bijective
#print axioms target_canonical_sphere_primitive
#print axioms tube_read_target_full_value
#print axioms nativeTubeRoleReadCoefficientTarget_holds
end Poincare4D.ActualNativeTubeRoleReadCoefficient
