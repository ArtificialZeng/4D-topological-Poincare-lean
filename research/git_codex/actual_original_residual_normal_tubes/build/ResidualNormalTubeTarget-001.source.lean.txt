import OriginalResidualBoundaryForget
import EmbeddedNormalNeighborhoodCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualNormalTubes
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualOriginalJointPlumbing ActualOriginalJointResidual ActualOriginalResidualBoundary
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Genuine quotient basis and COMPLETE original zero-section jet. -/
def NormalJet (d : ℂ → X) (v : Fin 2→∀ z:ℂ,TangentSpace JFour (d z))
    (H : ℂ × ℂ → X) (z : ℂ) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
    (∀ i,b i=(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) ∧
    ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
      mfderiv (IPlane.prod IPlane) JFour H (z,0)=L.toContinuousLinearMap ∧
      (∀ a:ℂ,L (a,0)=mfderiv IPlane JFour d z a) ∧
      (∀ w:ℂ,L (0,w)=frameColumn (fun i=>v i z) w)

/-- The OLD actual free immersed normal family on the WHOLE original disk.
It is internally PRODUCED in the original consumer, not an original assumption. -/
structure FullDiskNormalFamily (d : ℂ → X) (S : Set ℂ) where
  base : Set ℂ
  base_open : IsOpen base
  source_contains : S⊆base
  base_rank : ∀ z∈base,Injective (mfderiv IPlane JFour d z)
  base_interior : ∀ z∈base,JFour.IsInteriorPoint (d z)
  frame : Fin 2→∀ z:ℂ,TangentSpace JFour (d z)
  frame_smooth : ∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
    (fun z=>(⟨d z,frame i z⟩ : TangentBundle JFour X)) base
  radius : ℝ
  radius_pos : 0<radius
  H : ℂ × ℂ → X
  smooth_on : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (base ×ˢ ball (0:ℂ) radius)
  zero : ∀ z∈base,H (z,0)=d z
  jet : ∀ z∈base,NormalJet d frame H z
  full_rank : ∀ p∈base ×ˢ ball (0:ℂ) radius,
    Injective (mfderiv (IPlane.prod IPlane) JFour H p)

/-- SAME H/frame, no contractibility assumption on the actual residual subcore.
Retain all first jets and certify the WHOLE open product is an embedded tube. -/
structure SubcoreTube {d : ℂ → X} {S : Set ℂ}
    (F : FullDiskNormalFamily d S) (R : Set ℂ) (U : Set X) where
  base : Set ℂ
  base_open : IsOpen base
  source_contains : R⊆base
  base_subset : base⊆F.base
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<F.radius
  product_subset : base ×ˢ ball (0:ℂ) radius⊆F.base ×ˢ ball (0:ℂ) F.radius
  base_rank : ∀ z∈base,Injective (mfderiv IPlane JFour d z)
  base_interior : ∀ z∈base,JFour.IsInteriorPoint (d z)
  frame_smooth : ∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
    (fun z=>(⟨d z,F.frame i z⟩ : TangentBundle JFour X)) base
  smooth_on : ContMDiffOn (IPlane.prod IPlane) JFour ∞ F.H (base ×ˢ ball (0:ℂ) radius)
  zero : ∀ z∈base,F.H (z,0)=d z
  jet : ∀ z∈base,NormalJet d F.frame F.H z
  full_rank : ∀ p∈base ×ˢ ball (0:ℂ) radius,
    Injective (mfderiv (IPlane.prod IPlane) JFour F.H p)
  local_diffeomorph : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ F.H
    (base ×ˢ ball (0:ℂ) radius)
  open_embedding : IsOpenEmbedding (fun p : base ×ˢ ball (0:ℂ) radius => F.H p.val)
  image_in : MapsTo F.H (base ×ˢ ball (0:ℂ) radius) U

structure ResidualTubePair (cap g : ℂ → X) (S C : Set ℂ)
    (J : JointFinitePlumbing cap g S C) where
  capFamily : FullDiskNormalFamily cap S
  opposingFamily : FullDiskNormalFamily g C
  capAmbient : Set X
  opposingAmbient : Set X
  capAmbient_open : IsOpen capAmbient
  opposingAmbient_open : IsOpen opposingAmbient
  ambient_disjoint : Disjoint capAmbient opposingAmbient
  capTube : SubcoreTube capFamily (capResidual J) capAmbient
  opposingTube : SubcoreTube opposingFamily (opposingResidual J) opposingAmbient
  tube_images_disjoint : Disjoint
    (capFamily.H '' (capTube.base ×ˢ ball (0:ℂ) capTube.radius))
    (opposingFamily.H '' (opposingTube.base ×ˢ ball (0:ℂ) opposingTube.radius))

def sameFamilySubcoreTubeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S) (R : Set ℂ),
    IsCompact R → R⊆S → InjOn d R → ∀ U:Set X,IsOpen U → d '' R⊆U →
    Nonempty (SubcoreTube F R U)

def residualTubePairTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X),ContMDiff IPlane JFour ∞ cap → ContMDiff IPlane JFour ∞ g →
    ∀ (S C : Set ℂ),IsCompact S → IsCompact C →
    ∀ [ContractibleSpace S] [ContractibleSpace C],
    (∀ z∈S,Injective (mfderiv IPlane JFour cap z)) →
    (∀ z∈C,Injective (mfderiv IPlane JFour g z)) →
    (∀ z∈S,JFour.IsInteriorPoint (cap z)) →
    (∀ z∈C,JFour.IsInteriorPoint (g z)) →
    ∀ J:JointFinitePlumbing cap g S C,Nonempty (ResidualTubePair cap g S C J)

end Poincare4D.ActualOriginalResidualNormalTubes
#print axioms Poincare4D.ActualOriginalResidualNormalTubes.residualTubePairTarget
