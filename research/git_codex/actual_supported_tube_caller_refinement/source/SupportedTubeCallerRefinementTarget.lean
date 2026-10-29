import ResidualFamilyPhysicalCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedTubeCallerRefinement
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualUniformZeroFamilyRoom
open ActualResidualFamilyPhysicalRoom
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X} {F : FullDiskNormalFamily d S}

/-- SAME literal Psi/H on a smaller positive product, in an arbitrary actual
caller over compact time. Larger C source domain is retained for uniqueness. -/
structure SupportedTubeCallerRefinement (T : SubcoreTube F R U)
    (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (rho : ℝ)
    (C : ResidualFamilyPhysicalRoom T Psi rho) (V : Set X) where
  room : ResidualFamilyPhysicalRoom T Psi rho
  base_old : room.coordinate.base ⊆ C.coordinate.base
  radius_lt : room.coordinate.radius < C.coordinate.radius
  time_eq : room.coordinate.time = C.coordinate.time
  source_domain : room.coordinate.base ×ˢ ball (0:ℂ) room.coordinate.radius ⊆
    C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius
  caller_image : ∀ t ∈ Icc (0:ℝ) 1,
    MapsTo (fun p => F.H (Psi (t,p))) (room.coordinate.base ×ˢ ball (0:ℂ) room.coordinate.radius) V
  larger_joint_continuous : ContinuousOn (fun q : ℝ × (ℂ × ℂ) => F.H (Psi q))
    (C.coordinate.time ×ˢ (C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius))
  endpoint_injOn_larger : InjOn (fun p => F.H (Psi (1,p)))
    (C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius)

def supportedTubeCallerRefinementTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X) (F : FullDiskNormalFamily d S)
    (T : SubcoreTube F R U) (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (rho : ℝ)
    (C : ResidualFamilyPhysicalRoom T Psi rho),IsCompact R →
    ∀ V : Set X,IsOpen V → d '' R ⊆ V →
    Nonempty (SupportedTubeCallerRefinement T Psi rho C V)

end Poincare4D.ActualSupportedTubeCallerRefinement
#print axioms Poincare4D.ActualSupportedTubeCallerRefinement.supportedTubeCallerRefinementTarget
