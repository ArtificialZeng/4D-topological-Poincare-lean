import FootProductRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualEmbeddedNormalNeighborhood
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)
  (I : FootCoordinateInverse E) (R : ProductTargetRoom E I)

def productChange : ℂ × ℂ → ℂ × ℂ := I.coordinates.symm ∘ standardFootProduct E

lemma productChange_maps : MapsTo (productChange E I) (R.base ×ˢ ball (0:ℂ) R.radius) (footDomain E) :=
  fun _ hp => I.inverse_mem _ (R.target_coverage hp)

lemma productChange_local : IsLocalDiffeomorphOn ICoord ICoord ∞ (productChange E I)
    (R.base ×ˢ ball (0:ℂ) R.radius) := by
  intro p
  have hTarget : standardFootProduct E p.val∈I.coordinates.target := by
    rw [I.target_eq];exact R.target_coverage p.property
  have hi := I.coordinates.symm.isLocalDiffeomorphAt ICoord ICoord ∞ hTarget
  exact IsLocalDiffeomorphAt.comp ICoord (ℂ × ℂ)
    ((standardFootDiffeomorph E).isLocalDiffeomorph p.val) hi

lemma productChange_smooth : ContDiffOn ℝ ∞ (productChange E I) (R.base ×ˢ ball (0:ℂ) R.radius) :=
  (productChange_local E I R).contMDiffOn.contDiffOn

lemma productChange_identity (p : ℂ × ℂ) (hp : p∈R.base ×ˢ ball (0:ℂ) R.radius) :
    actualAnnularCoordinate right e F.H (productChange E I p)=standardFootProduct E p :=
  I.right_inverse _ (R.target_coverage hp)

lemma productChange_zero (z : ℂ) (hz : z∈R.base) : productChange E I (z,0)=(z,0) := by
  change I.coordinates.symm (standardFootProduct E (z,0))=(z,0)
  have heq : standardFootProduct E (z,0)=actualAnnularCoordinate right e F.H (z,0) := by
    rw [foot_normalized_zero E.room z (R.base_subset hz)]
    simp [standardFootProduct]
  rw [heq]
  exact I.left_inverse _ ⟨R.base_subset hz,mem_ball_self E.room.normalRadius_pos⟩

lemma productChange_ambient_zero (z : ℂ) (hz : z∈R.base) :
    F.H (productChange E I (z,0))=d z := by
  rw [productChange_zero E I R z hz]
  exact E.room.footTube.zero z (E.room.base_tube (R.base_subset hz))

lemma productChange_chart (p : ℂ × ℂ) (hp : p∈R.base ×ˢ ball (0:ℂ) R.radius) :
    e (F.H (productChange E I p))=(outputNormalization right).symm (standardFootProduct E p) := by
  have h := congrArg (outputNormalization right).symm (productChange_identity E I R p hp)
  exact (outputNormalization right).symm_apply_apply _ |>.symm.trans h

lemma productChange_reverse_left (p : ℂ × ℂ) (hp : p∈R.base ×ˢ ball (0:ℂ) R.radius) :
    standardFootInverse E (actualAnnularCoordinate right e F.H (productChange E I p))=p := by
  rw [productChange_identity E I R p hp,standardFootInverse_left]

lemma productChange_reverse_right (p : ℂ × ℂ) (hp : p∈productChange E I '' (R.base ×ˢ ball (0:ℂ) R.radius)) :
    productChange E I (standardFootInverse E (actualAnnularCoordinate right e F.H p))=p := by
  obtain ⟨q,hq,rfl⟩ := hp
  rw [productChange_reverse_left E I R q hq]

lemma productChange_reverse_maps : MapsTo (standardFootInverse E ∘ actualAnnularCoordinate right e F.H)
    (productChange E I '' (R.base ×ˢ ball (0:ℂ) R.radius)) (R.base ×ˢ ball (0:ℂ) R.radius) := by
  rintro _ ⟨p,hp,rfl⟩
  change standardFootInverse E (actualAnnularCoordinate right e F.H (productChange E I p))∈_
  rw [productChange_reverse_left E I R p hp]
  exact hp

lemma productChange_open_embedding : IsOpenEmbedding
    (fun p : R.base ×ˢ ball (0:ℂ) R.radius => productChange E I p.val) := by
  have hInj : InjOn (productChange E I) (R.base ×ˢ ball (0:ℂ) R.radius) := by
    intro p hp q hq heq
    have h := congrArg (standardFootInverse E ∘ actualAnnularCoordinate right e F.H) heq
    simpa only [Function.comp_apply,productChange_reverse_left E I R p hp,
      productChange_reverse_left E I R q hq] using h
  exact open_embedding_of_local_homeomorph_on (productChange E I) _
    (R.base_open.prod isOpen_ball) (productChange_local E I R).isLocalHomeomorphOn hInj

end Poincare4D.ActualOriginalFootProduct
