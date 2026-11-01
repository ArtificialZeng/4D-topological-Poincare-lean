import GivenCoordinatesSeedCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualSmoothNormalTrivialization ActualGlobalPlumbingCompatibility

theorem actual_given_smooth_coordinates_free_seed : givenSmoothCoordinatesFreeSeedTarget :=
  givenSmoothCoordinatesFreeSeedTarget_holds

theorem actual_given_smooth_coordinates_free_seed_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (B : SmoothNormalCoordinateData d hd S),
    ∃ F : FreeImmersion d S,F.v=B.frame ∧ F.Omega⊆(B.room.omega : Set ℂ) :=
  actual_given_smooth_coordinates_free_seed
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
#print axioms Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.actual_given_smooth_coordinates_free_seed
