import OriginalFootNormalForget
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalTransition
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}

def footDomain (E : FullFootNormalData F e N center r coordRadius right) : Set (ℂ × ℂ) :=
  E.room.base ×ˢ ball (0:ℂ) E.room.normalRadius

def centerNormal (E : FullFootNormalData F e N center r coordRadius right) : ℂ ≃L[ℝ] ℂ :=
  E.normal ⟨center,E.room.foot_inside (mem_closedBall_self E.room.radius_pos.le)⟩

def standardFootProduct (E : FullFootNormalData F e N center r coordRadius right) : ℂ × ℂ → ℂ × ℂ :=
  fun p => (p.1-center,centerNormal E p.2)

def standardFootInverse (E : FullFootNormalData F e N center r coordRadius right) : ℂ × ℂ → ℂ × ℂ :=
  fun q => (q.1+center,(centerNormal E).symm q.2)

def standardFootLinear (E : FullFootNormalData F e N center r coordRadius right) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((centerNormal E).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- Native smooth inverse of SAME normalized coordinate on its ENTIRE actual
open image. Neither an inverse nor coverage is an original success assumption. -/
structure FootCoordinateInverse (E : FullFootNormalData F e N center r coordRadius right) where
  coordinates : PartialDiffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞
  source_eq : coordinates.source=footDomain E
  target_eq : coordinates.target=actualAnnularCoordinate right e F.H '' footDomain E
  forward_eq : ∀ p,coordinates p=actualAnnularCoordinate right e F.H p
  inverse_mem : ∀ q∈actualAnnularCoordinate right e F.H '' footDomain E,
    coordinates.symm q∈footDomain E
  left_inverse : ∀ p∈footDomain E,coordinates.symm (actualAnnularCoordinate right e F.H p)=p
  right_inverse : ∀ q∈actualAnnularCoordinate right e F.H '' footDomain E,
    actualAnnularCoordinate right e F.H (coordinates.symm q)=q

/-- SAME H and SAME original foot marking; a genuine full-product nonlinear
source reparametrization, not merely equality of normal derivatives. -/
structure FootProductReparam (E : FullFootNormalData F e N center r coordRadius right) where
  inverse : FootCoordinateInverse E
  base : Set ℂ
  base_open : IsOpen base
  foot_inside : closedBall center r⊆base
  base_subset : base⊆E.room.base
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<E.room.normalRadius
  target_coverage : MapsTo (standardFootProduct E) (base ×ˢ ball (0:ℂ) radius)
    (actualAnnularCoordinate right e F.H '' footDomain E)
  K : ℂ × ℂ → ℂ × ℂ
  K_eq : ∀ p,K p=inverse.coordinates.symm (standardFootProduct E p)
  K_maps : MapsTo K (base ×ˢ ball (0:ℂ) radius) (footDomain E)
  smooth_K : ContDiffOn ℝ ∞ K (base ×ˢ ball (0:ℂ) radius)
  native_smooth_K : ContMDiffOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ K
    (base ×ˢ ball (0:ℂ) radius)
  local_K : IsLocalDiffeomorphOn ICoord ICoord ∞ K (base ×ˢ ball (0:ℂ) radius)
  open_embedding : IsOpenEmbedding (fun p : base ×ˢ ball (0:ℂ) radius => K p.val)
  product_identity : ∀ p∈base ×ˢ ball (0:ℂ) radius,
    actualAnnularCoordinate right e F.H (K p)=standardFootProduct E p
  zero : ∀ z∈base,K (z,0)=(z,0)
  ambient_zero : ∀ z∈base,F.H (K (z,0))=d z
  chart_product : ∀ p∈base ×ˢ ball (0:ℂ) radius,
    e (F.H (K p))=(outputNormalization right).symm (standardFootProduct E p)
  reverse_maps : MapsTo (standardFootInverse E ∘ actualAnnularCoordinate right e F.H)
    (K '' (base ×ˢ ball (0:ℂ) radius)) (base ×ˢ ball (0:ℂ) radius)
  reverse_left : ∀ p∈base ×ˢ ball (0:ℂ) radius,
    standardFootInverse E (actualAnnularCoordinate right e F.H (K p))=p
  reverse_right : ∀ p∈K '' (base ×ˢ ball (0:ℂ) radius),
    K (standardFootInverse E (actualAnnularCoordinate right e F.H p))=p
  zero_derivative : ∀ (z : ℂ) (hz : z∈base),fderiv ℝ K (z,0)=
    (E.derivative ⟨z,base_subset hz⟩).symm.toContinuousLinearMap.comp (standardFootLinear E)
  native_normal : ∀ (z : ℂ) (hz : z∈base),∀ w : ℂ,
    (mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) K (z,0) (0,w)).2=
      (E.normal ⟨z,base_subset hz⟩).symm (centerNormal E w)
  native_quotient : ∀ (z : ℂ) (hz : z∈base),
    ∃ (L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z))
      (hTan : ∀ a : ℂ,L (a,0)=mfderiv IPlane JFour d z a),
      mfderiv (IPlane.prod IPlane) JFour F.H (z,0)=L.toContinuousLinearMap ∧
      (∀ w : ℂ,L (0,w)=frameColumn (fun i => F.frame i z) w) ∧
      ∀ w : ℂ,trueNormalQuotientEquiv
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z)
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L) hTan
        (Submodule.Quotient.mk (tangentTransport (ambient_zero z hz)
          (mfderiv (IPlane.prod IPlane) JFour (F.H ∘ K) (z,0) (0,w))))=
        (E.normal ⟨z,base_subset hz⟩).symm (centerNormal E w)

def footCoordinateInverseTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (E : FullFootNormalData F e N center r coordRadius right),Nonempty (FootCoordinateInverse E)

def footProductReparamTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (E : FullFootNormalData F e N center r coordRadius right),Nonempty (FootProductReparam E)

end Poincare4D.ActualOriginalFootProduct
#print axioms Poincare4D.ActualOriginalFootProduct.footCoordinateInverseTarget
#print axioms Poincare4D.ActualOriginalFootProduct.footProductReparamTarget
