import NativeTubeRoleCoefficientMain
import NativeTubeIntegralDegreeMain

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
open ActualNativeTubeIntegralDegree
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual SAME canonical class transported by the real target
homeomorphism, defined independently of every degree or desired coefficient. -/
def targetCanonicalSphereClass {r : ℝ} {Y : Type} [TopologicalSpace Y]
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eY : OnePoint (NormalBall r) ≃ₜ Y) : integralSingularHomology 2 Y :=
  integralSingularHomologyMap 2
    (⟨eT.symm.trans eY,(eT.symm.trans eY).continuous⟩ : C(CleanSphereArcs.SphereTwo,Y))
    integralCanonicalSphereClass

/-- The full signed VALUE dictionary. ONE role unit precedes ALL normal
values and target homeomorphisms; the actual transported canonical generator
is internally bijective and never supplied as a successful input. -/
def nativeTubeRoleReadCoefficientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (hr : 0<r) (_hs : 0<s)
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (eS : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo),
    ∃ eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo,
      eT = normalDiskOnePointSphere r hr ∧
      ∃ u : ℤ, (u=1 ∨ u= -1) ∧
        (∀ a : NormalBall r, ∀ b : NormalBall s,
          tubeIncidenceDegree Q S eS (sliceMap O T a)=
            u*tubeIncidenceDegree O T eT (sliceMap Q S b)) ∧
        ∀ (Y : Type) [TopologicalSpace Y]
          (eY : OnePoint (NormalBall r) ≃ₜ Y),
          Function.Bijective (fun k : ℤ => k • targetCanonicalSphereClass eT eY) ∧
          ∀ (a : NormalBall r) (b : NormalBall s),
            integralSingularHomologyMap 2
                (tubeReadToTarget O T eY (sliceMap Q S b)) integralCanonicalSphereClass=
              (u*tubeIncidenceDegree Q S eS (sliceMap O T a)) •
                targetCanonicalSphereClass eT eY

#print axioms targetCanonicalSphereClass
#print axioms nativeTubeRoleReadCoefficientTarget
end Poincare4D.ActualNativeTubeRoleReadCoefficient
