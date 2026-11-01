import OriginalBandCollapseConsumer
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalParallelCollapseHomotopy
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualOriginalNormalTubeCollapse ActualWhitneyMeetingEndpointSignComparison

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The actual straight normal path remains in the SAME original open normal disk. -/
def normalInterpolate {r : ℝ} (v₀ v₁ : NormalBall r) (t : unitInterval) : NormalBall r :=
  ⟨(1-(t:ℝ)) • v₀.val+(t:ℝ) • v₁.val,by
    have h₀ : v₀.val∈Metric.ball (0:E2) r := by simpa only [Metric.mem_ball,dist_zero_right] using v₀.property
    have h₁ : v₁.val∈Metric.ball (0:E2) r := by simpa only [Metric.mem_ball,dist_zero_right] using v₁.property
    have h := (convex_ball (0:E2) r) h₀ h₁ (sub_nonneg.mpr t.property.2) t.property.1 (by ring : (1-(t:ℝ))+(t:ℝ)=1)
    simpa only [Metric.mem_ball,dist_zero_right] using h⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)

/-- Joint family on the original tube and the original metric/native source identification. -/
def nativeTubeFamily (p : NormalBall r × CleanSphereArcs.SphereTwo) : X :=
  (T (p.1,cellBoundary3Sphere.symm p.2)).val

/-- The genuine old fixed-parameter parallel sphere, with its unchanged source. -/
def nativeTubeSphere (v : NormalBall r) : C(CleanSphereArcs.SphereTwo,X) :=
  ⟨fun z=>nativeTubeFamily O T (v,z),
    (normalSlice_smooth O T v).continuous.comp cellBoundary3Sphere.symm.continuous⟩

/-- Exact geometric homotopy target. No successful homotopy, degree or signed cancellation is an input. -/
def parallelCollapseHomotopyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (v₀ v₁ : NormalBall r),
    Continuous (nativeTubeFamily O T) ∧
    Continuous (fun p : unitInterval × CleanSphereArcs.SphereTwo =>
      nativeTubeFamily O T (normalInterpolate v₀ v₁ p.1,p.2)) ∧
    ∃ H : (nativeTubeSphere O T v₀).Homotopy (nativeTubeSphere O T v₁),
      (∀ p,H p=nativeTubeFamily O T (normalInterpolate v₀ v₁ p.1,p.2)) ∧
      ∃ K : (collapsedSphereMap Q S e (nativeTubeSphere O T v₀)).Homotopy
        (collapsedSphereMap Q S e (nativeTubeSphere O T v₁)),
        (∀ p,K p=e (normalTubeCollapse Q S (H p))) ∧
        ∀ (t : unitInterval) (b : NormalBall s),
          {z | K (t,z)=e (b : OnePoint (NormalBall s))}=
            {z | nativeTubeSphere O T (normalInterpolate v₀ v₁ t) z∈range (sliceMap Q S b)} ∧
          range (nativeTubeSphere O T (normalInterpolate v₀ v₁ t)) ∩ range (sliceMap Q S b)=
            nativeTubeSphere O T (normalInterpolate v₀ v₁ t) ''
              {z | K (t,z)=e (b : OnePoint (NormalBall s))}

end Poincare4D.ActualOriginalParallelCollapseHomotopy
#print axioms Poincare4D.ActualOriginalParallelCollapseHomotopy.parallelCollapseHomotopyTarget
