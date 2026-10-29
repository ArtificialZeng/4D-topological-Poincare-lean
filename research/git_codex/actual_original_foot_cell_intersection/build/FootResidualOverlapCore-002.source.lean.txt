import FootCellAttachmentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCell
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersedNormalThickening
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] in
/-- Only relative continuity on the ACTUAL open K-domain is used. Uniform
room comes from the real compact original circle, not shared H alone. -/
theorem produce_foot_residual_overlap {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
    (A : AnnularOverlap F T e N center r coordRadius right)
    (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) : Nonempty (FootResidualOverlap A E K) := by
  let V : Set (ℂ × ℂ) := (K.base ×ˢ ball (0:ℂ) K.radius) ∩
    K.K ⁻¹' (T.base ×ˢ ball (0:ℂ) T.radius)
  have hV : IsOpen V := K.smooth_K.continuousOn.isOpen_inter_preimage
    (K.base_open.prod isOpen_ball) (T.base_open.prod isOpen_ball)
  have hCircle : IsCompact (sphere center r) := isCompact_sphere center r
  have hZero : ∀ z∈sphere center r,(z,(0:ℂ))∈V := by
    intro z hz
    have hzBase := K.foot_inside (sphere_subset_closedBall hz)
    refine ⟨⟨hzBase,mem_ball_self K.radius_pos⟩,?_⟩
    change K.K (z,0)∈T.base ×ˢ ball (0:ℂ) T.radius
    rw [K.zero z hzBase]
    exact ⟨A.annulus_base (A.circle_inside hz),mem_ball_self T.radius_pos⟩
  obtain ⟨O,hO,hKO,eta,hEta,hProduct⟩ :=
    compact_source_normal_radius (sphere center r) hCircle V hV hZero
  obtain ⟨eps,hEps,hThick⟩ := hCircle.exists_thickening_subset_open hO hKO
  let width := min eps (min (r/2) A.width)
  have hWidth : 0<width := lt_min hEps (lt_min (half_pos E.room.radius_pos) A.width_pos)
  have hWidthLt : width<r := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self E.room.radius_pos))
  have hAnn : sourceAnnulus center r width⊆O :=
    (thickening_mono (min_le_left _ _) _).trans hThick
  let rho := min eta (K.radius/2)
  have hRho : 0<rho := lt_min hEta (half_pos K.radius_pos)
  have hRhoLt : rho<K.radius := (min_le_right _ _).trans_lt (half_lt_self K.radius_pos)
  have hRoom : sourceAnnulus center r width ×ˢ ball (0:ℂ) rho⊆V := by
    intro p hp
    exact hProduct ⟨hAnn hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩
  have hDomain : sourceAnnulus center r width ×ˢ ball (0:ℂ) rho⊆
      K.base ×ˢ ball (0:ℂ) K.radius := fun _ hp => (hRoom hp).1
  refine ⟨{
    width := width
    width_pos := hWidth
    width_lt := hWidthLt
    width_le := (min_le_right _ _).trans (min_le_right _ _)
    radius := rho
    radius_pos := hRho
    radius_lt := hRhoLt
    source_subset := hDomain
    old_domain := fun _ hp => (hRoom hp).2
    original_mark := ?_
    parameter_left := fun p hp => K.reverse_left p (hDomain hp)
    parameter_right := ?_ }⟩
  · intro z hz
    exact K.zero z (hDomain (show (z,(0:ℂ))∈sourceAnnulus center r width ×ˢ ball (0:ℂ) rho from
      ⟨hz,mem_ball_self hRho⟩)).1
  · intro p hp
    exact K.reverse_right p (image_mono hDomain hp)

theorem footResidualOverlapTarget_holds : footResidualOverlapTarget := by
  intro X _ _ _ _ d S R U F T e N center r coordRadius right A E K
  exact produce_foot_residual_overlap A E K

end Poincare4D.ActualOriginalFootCell
#print axioms Poincare4D.ActualOriginalFootCell.footResidualOverlapTarget_holds
