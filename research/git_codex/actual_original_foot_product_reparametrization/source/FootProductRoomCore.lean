import FootCoordinateInverseCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualImmersedNormalThickening
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)

structure ProductTargetRoom (I : FootCoordinateInverse E) where
  base : Set ℂ
  base_open : IsOpen base
  foot_inside : closedBall center r⊆base
  base_subset : base⊆E.room.base
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<E.room.normalRadius
  target_coverage : MapsTo (standardFootProduct E) (base ×ˢ ball (0:ℂ) radius)
    (actualAnnularCoordinate right e F.H '' footDomain E)

/-- Compact control is applied in the ACTUAL coordinate IMAGE, then pulled
back by literal target product map. It is not an assumed coverage condition. -/
theorem produce_product_target_room (I : FootCoordinateInverse E) : Nonempty (ProductTargetRoom E I) := by
  let V : Set (ℂ × ℂ) := (E.room.base ×ˢ univ) ∩ standardFootProduct E ⁻¹' I.coordinates.target
  have hV : IsOpen V := (E.room.base_open.prod isOpen_univ).inter
    (I.coordinates.open_target.preimage (standardFootDiffeomorph E).toHomeomorph.continuous)
  have hZero : ∀ z∈closedBall center r,(z,(0:ℂ))∈V := by
    intro z hz
    have hzBase := E.room.foot_inside hz
    refine ⟨⟨hzBase,mem_univ _⟩,?_⟩
    have heq : standardFootProduct E (z,0)=actualAnnularCoordinate right e F.H (z,0) := by
      rw [foot_normalized_zero E.room z hzBase]
      simp [standardFootProduct]
    rw [mem_preimage,heq,I.target_eq]
    exact mem_image_of_mem _ ⟨hzBase,mem_ball_self E.room.normalRadius_pos⟩
  obtain ⟨O,hO,hKO,eta,hEta,hProduct⟩ :=
    compact_source_normal_radius (closedBall center r) (isCompact_closedBall center r) V hV hZero
  let rho := min eta (E.room.normalRadius/2)
  have hRho : 0<rho := lt_min hEta (half_pos E.room.normalRadius_pos)
  have hRhoLt : rho<E.room.normalRadius := (min_le_right _ _).trans_lt (half_lt_self E.room.normalRadius_pos)
  refine ⟨{
    base := O
    base_open := hO
    foot_inside := hKO
    base_subset := by
      intro z hz
      exact (hProduct (show (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) eta from
        ⟨hz,mem_ball_self hEta⟩)).1.1
    radius := rho
    radius_pos := hRho
    radius_lt := hRhoLt
    target_coverage := ?_ }⟩
  intro p hp
  rw [←I.target_eq]
  exact (hProduct ⟨hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩).2

end Poincare4D.ActualOriginalFootProduct
