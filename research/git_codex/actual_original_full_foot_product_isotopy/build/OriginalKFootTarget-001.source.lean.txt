import FootIsotopyTarget
import FootIsotopyClosedCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFootProductIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualNativeNormalLinearization ActualOriginalJointPlumbing ActualOriginalFiniteCollars
open ActualFootIsotopyAnnularControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}


/-- All local room/isotopy choices concern the OLD literal B/E/K; the complete
previous packet and source parameters are inputs, never reselected. -/
structure OriginalKFootBranch (B : CollarBundle X) where
  isotopy : FootProductIsotopy B.selected.foot B.selected.product (footDomain B.selected.foot)
  annulus : FootIsotopyAnnularControl B (footDomain B.selected.foot) isotopy
  closed : ClosedFootIsotopyAnnularControl B (footDomain B.selected.foot) isotopy annulus
  native_smooth : ∀ t∈isotopy.time,ContMDiffOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞
    (fun p => kIsotopy B.selected.product.K B.center (t,p))
    (isotopy.base ×ˢ ball (0:ℂ) isotopy.radius)
  physical_native_smooth : ∀ t∈isotopy.time,ContMDiffOn (IPlane.prod IPlane) JFour ∞
    (fun p => B.F.H (kIsotopy B.selected.product.K B.center (t,p)))
    (isotopy.base ×ˢ ball (0:ℂ) isotopy.radius)
  native_horizontal : ∀ t∈isotopy.time,∀ z∈isotopy.base,∀ a : ℂ,
    mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane)
      (fun p => kIsotopy B.selected.product.K B.center (t,p)) (z,0) (a,0)=(a,0)

def AllOriginalKFootIsotopies {cap g : ℂ → X} {S C : Set ℂ}
    {J : JointFinitePlumbing cap g S C} (D : ResidualTubePair cap g S C J)
    (B : ∀ i,BranchPacket D i) : Prop :=
  ∀ i,Nonempty (OriginalKFootBranch (branchBundle D i (B i)))

def allOriginalKFootIsotopiesTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i),
    AllOriginalKFootIsotopies D B

end Poincare4D.ActualFootProductIsotopy
#print axioms Poincare4D.ActualFootProductIsotopy.allOriginalKFootIsotopiesTarget
