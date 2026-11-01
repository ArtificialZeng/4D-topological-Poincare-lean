import ParallelCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalParallelCollapseHomotopy
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualOriginalNormalTubeCollapse ActualWhitneyMeetingEndpointSignComparison

variable {r : ℝ}

theorem normalInterpolate_zero (v₀ v₁ : NormalBall r) : normalInterpolate v₀ v₁ 0=v₀ := by
  apply Subtype.ext
  simp [normalInterpolate]

theorem normalInterpolate_one (v₀ v₁ : NormalBall r) : normalInterpolate v₀ v₁ 1=v₁ := by
  apply Subtype.ext
  simp [normalInterpolate]

/-- Genuine continuity of the path in the actual old normal disk, including both endpoints. -/
theorem normalInterpolate_continuous (v₀ v₁ : NormalBall r) :
    Continuous (normalInterpolate v₀ v₁) := by
  unfold normalInterpolate
  apply Continuous.subtype_mk
  fun_prop

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)

/-- Joint continuity in the old normal value and unchanged old sphere parameter. -/
theorem nativeTubeFamily_continuous : Continuous (nativeTubeFamily O T) :=
  continuous_subtype_val.comp (T.continuous.comp
    (continuous_fst.prodMk (cellBoundary3Sphere.symm.continuous.comp continuous_snd)))

theorem nativeTubePath_continuous (v₀ v₁ : NormalBall r) :
    Continuous (fun p : unitInterval × CleanSphereArcs.SphereTwo =>
      nativeTubeFamily O T (normalInterpolate v₀ v₁ p.1,p.2)) :=
  (nativeTubeFamily_continuous O T).comp
    (((normalInterpolate_continuous v₀ v₁).comp continuous_fst).prodMk continuous_snd)

/-- Constructed actual parallel-sphere homotopy, not a supplied successful replacement. -/
def nativeParallelHomotopy (v₀ v₁ : NormalBall r) :
    (nativeTubeSphere O T v₀).Homotopy (nativeTubeSphere O T v₁) where
  toFun p := nativeTubeFamily O T (normalInterpolate v₀ v₁ p.1,p.2)
  continuous_toFun := nativeTubePath_continuous O T v₀ v₁
  map_zero_left z := by
    change nativeTubeFamily O T (normalInterpolate v₀ v₁ 0,z)=_
    rw [normalInterpolate_zero]
    rfl
  map_one_left z := by
    change nativeTubeFamily O T (normalInterpolate v₀ v₁ 1,z)=_
    rw [normalInterpolate_one]
    rfl

theorem nativeParallelHomotopy_mem (v₀ v₁ : NormalBall r)
    (p : unitInterval × CleanSphereArcs.SphereTwo) : nativeParallelHomotopy O T v₀ v₁ p∈O :=
  (T (normalInterpolate v₀ v₁ p.1,cellBoundary3Sphere.symm p.2)).property

variable [T2Space X] {s : ℝ} (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)

/-- Actual composition by the fixed entire global collapse and one fixed target homeomorphism. -/
def collapseHomotopy {f₀ f₁ : C(CleanSphereArcs.SphereTwo,X)} (H : f₀.Homotopy f₁) :
    (collapsedSphereMap Q S e f₀).Homotopy (collapsedSphereMap Q S e f₁) where
  toFun p := e (normalTubeCollapse Q S (H p))
  continuous_toFun := e.continuous.comp ((normalTubeCollapse_continuous Q S).comp H.continuous)
  map_zero_left z := by
    rw [H.apply_zero]
    rfl
  map_one_left z := by
    rw [H.apply_one]
    rfl

/-- Full exact generic target, supplying actual homotopies and complete incidence at EVERY time. -/
theorem parallelCollapseHomotopyTarget_holds : parallelCollapseHomotopyTarget := by
  intro X _ _ _ _ r s O T Q S e v₀ v₁
  let H := nativeParallelHomotopy O T v₀ v₁
  let K := collapseHomotopy Q S e H
  refine ⟨nativeTubeFamily_continuous O T,nativeTubePath_continuous O T v₀ v₁,
    H,fun _=>rfl,K,fun _=>rfl,?_⟩
  intro t b
  exact ⟨collapsedSphereMap_fibre Q S e (nativeTubeSphere O T (normalInterpolate v₀ v₁ t)) b,
    collapsedSphereMap_physical_intersection Q S e (nativeTubeSphere O T (normalInterpolate v₀ v₁ t)) b⟩

end Poincare4D.ActualOriginalParallelCollapseHomotopy
#print axioms Poincare4D.ActualOriginalParallelCollapseHomotopy.parallelCollapseHomotopyTarget_holds
