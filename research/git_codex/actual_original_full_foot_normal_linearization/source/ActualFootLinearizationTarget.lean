import UniformNativeLinearizationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}

def nativeFootCaller (_E : FullFootNormalData F e N center r coordRadius right) : Set (ℂ × ℂ) :=
  (outputNormalization right).symm ⁻¹' (e.target ∩ e.symm ⁻¹' N)

def physicalFootInterpolation (_E : FullFootNormalData F e N center r coordRadius right)
    (q : ℝ × (ℂ × ℂ)) : X :=
  e.symm ((outputNormalization right).symm
    (nativeInterpolation (actualAnnularCoordinate right e F.H) center q))

/-- SAME actual normal room, original chart/H/frame/complete jet and source
parameter; genuinely uniform product and physical isotopy, not just local algebra. -/
structure ActualFootLinearization (E : FullFootNormalData F e N center r coordRadius right) where
  uniform : UniformNativeLinearization (actualAnnularCoordinate right e F.H) center
    E.room.base E.room.normalRadius (closedBall center r) (nativeFootCaller E)
  physical_smooth : ContMDiffOn 𝓘(ℝ,ℝ × (ℂ × ℂ)) JFour ∞ (physicalFootInterpolation E)
    (uniform.time ×ˢ (uniform.base ×ˢ ball (0:ℂ) uniform.radius))
  physical_in : ∀ t∈uniform.time,MapsTo (fun p => physicalFootInterpolation E (t,p))
    (uniform.base ×ˢ ball (0:ℂ) uniform.radius) N
  physical_zero : ∀ t∈uniform.time,∀ z∈uniform.base,physicalFootInterpolation E (t,(z,0))=d z
  physical_one : ∀ p∈uniform.base ×ˢ ball (0:ℂ) uniform.radius,physicalFootInterpolation E (1,p)=F.H p
  physical_embedding : ∀ t∈uniform.time,IsOpenEmbedding
    (fun p : uniform.base ×ˢ ball (0:ℂ) uniform.radius => physicalFootInterpolation E (t,p.val))
  physical_complete_jet : ∀ t∈uniform.time,∀ z∈uniform.base,
    mfderiv ICoord JFour (fun p => physicalFootInterpolation E (t,p)) (z,0)=mfderiv ICoord JFour F.H (z,0)

def actualFootLinearizationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (E : FullFootNormalData F e N center r coordRadius right),
    IsOpen N → Nonempty (ActualFootLinearization E)

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.actualFootLinearizationTarget
