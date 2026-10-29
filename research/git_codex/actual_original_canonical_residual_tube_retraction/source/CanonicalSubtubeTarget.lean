import PlanarStrongCollarMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Generic SAME-H leaf used by the original TWO-tube consumer. The actual
original hole families/source equality are NOT assumed by the eventual original
terminal; this generic leaf lists them honestly until that supplier is proved. -/
structure CanonicalSubtube {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {outer : ℝ} {ι : Type}
    (P : PlanarHoles outer ι) (T : SubcoreTube F R U) where
  source_eq : R=planarResidual P
  collar : PlanarStrongCollarV2 P T.base
  refinement : ExistingTubeRefinement T U
  base_eq : refinement.tube.base=planarCollar P collar.delta
  radius_eq : refinement.tube.radius=T.radius/2
  coordinates : (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2)) ≃ₜ
    (F.H '' (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2)))
  coordinates_value : ∀ p,(coordinates p).val=F.H p.val
  productHomotopy : I × (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2)) →
    (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2))
  product_continuous : Continuous productHomotopy
  product_formula : ∀ p,(productHomotopy p).val=
    ((collar.homotopy (p.1,⟨p.2.val.1,p.2.property.1⟩)).val,(1-(p.1:ℝ)) • p.2.val.2)
  product_zero : ∀ p,productHomotopy (0,p)=p
  product_one : ∀ p,(productHomotopy (1,p)).val=
    ((collar.retract ⟨p.val.1,p.property.1⟩).val,0)
  product_fixed : ∀ (t : I) (p : planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2)),
    p.val.1∈R → p.val.2=0 → productHomotopy (t,p)=p
  zero_in_image : d '' R⊆F.H '' (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2))
  physicalHomotopy : I × (F.H '' (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2))) →
    (F.H '' (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2)))
  physical_continuous : Continuous physicalHomotopy
  physical_coordinates : ∀ (t : I) p,physicalHomotopy (t,coordinates p)=coordinates (productHomotopy (t,p))
  physical_zero : ∀ x,physicalHomotopy (0,x)=x
  physical_one : ∀ x,(physicalHomotopy (1,x)).val∈d '' R
  physical_fixed : ∀ (t : I) (x : F.H '' (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2))),
    x.val∈d '' R → physicalHomotopy (t,x)=x
  whole_image_old : F.H '' (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2))⊆actualTubeImage T
  whole_image_in : F.H '' (planarCollar P collar.delta ×ˢ ball (0:ℂ) (T.radius/2))⊆U

def canonicalSubtubeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X) (F : FullDiskNormalFamily d S)
    (T : SubcoreTube F R U) (outer : ℝ) (ι : Type) (P : PlanarHoles outer ι),
    R=planarResidual P → Nonempty (CanonicalSubtube P T)

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.canonicalSubtubeTarget
