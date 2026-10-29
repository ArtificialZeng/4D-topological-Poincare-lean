import FootSourceCircleCutoffTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFootSourceCircleCutoff
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalFootCell ActualOriginalResidualPlumbingOverlap ActualFootProductIsotopy
open ActualFootIsotopyAnnularControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- BOTH source base inclusions follow from the actual annular isotopy room.
The old residual inclusion uses time zero and the literal identity endpoint. -/
lemma annular_source_in_actual_bases (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V)
    (A : FootIsotopyAnnularControl B V P) {z : ℂ}
    (hz : z ∈ sourceAnnulus B.center B.P.plumbing.radius A.width) :
    z ∈ P.base ∩ B.T.base := by
  have hp : (z,(0:ℂ)) ∈ sourceAnnulus B.center B.P.plumbing.radius A.width ×ˢ ball (0:ℂ) A.radius :=
    ⟨hz,mem_ball_self A.radius_pos⟩
  have hP := A.source_subset hp
  have hOld := A.old_domain 0 ⟨le_rfl,zero_le_one⟩ hp
  change kIsotopy B.selected.product.K B.center (0,(z,0)) ∈
    B.T.base ×ˢ ball (0:ℂ) B.T.radius at hOld
  rw [P.start (z,0) hP] at hOld
  exact ⟨hP.1,hOld.1⟩

/-- Exact original radial parameters enter the CLOSED thickening at their own
cut bound, including both boundary levels. No source/radius is reselected. -/
lemma actual_radial_in_closed_thickening (B : CollarBundle X) (width : ℝ)
    (u : Circle) (cut : ℝ) (hcut : cut ∈ Icc (-width) width) :
    B.center+(B.P.plumbing.radius+cut)*(u:ℂ) ∈
      cthickening width (sphere B.center B.P.plumbing.radius) := by
  apply mem_cthickening_of_dist_le _ (B.center+B.P.plumbing.radius*(u:ℂ)) _ _
    (footCircle_sphere B.center B.P.plumbing.radius_pos u)
  rw [collar_radial_distance]
  exact abs_le.mpr hcut

/-- Actual compact source circle and open caller give a smooth cutoff ONE on
an entire positive CLOSED circular collar, with compact support inside the
SAME actual annular room. Existing Mathlib smooth Urysohn supplies the function. -/
theorem produce_foot_source_circle_cutoff (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V)
    (A : FootIsotopyAnnularControl B V P) (W : Set ℂ)
    (hW : IsOpen W) (hCircleW : sphere B.center B.P.plumbing.radius ⊆ W) :
    Nonempty (FootSourceCircleCutoff B V P A W) := by
  let U := W ∩ sourceAnnulus B.center B.P.plumbing.radius A.width
  have hU : IsOpen U := hW.inter isOpen_thickening
  have hCircle := actual_source_circle_compact B
  have hCircleU : sphere B.center B.P.plumbing.radius ⊆ U := by
    intro z hz
    exact ⟨hCircleW hz,self_subset_thickening A.width_pos _ hz⟩
  obtain ⟨G,hG,hCircleG,hClosureGU,hCompactG⟩ :=
    exists_open_between_and_isCompact_closure hCircle hU hCircleU
  obtain ⟨delta,hDelta,hThick⟩ := hCircle.exists_cthickening_subset_open hG hCircleG
  let width := min delta (min (A.width/2) (B.selected.collar.room.eps/2))
  have hWidth : 0 < width := lt_min hDelta
    (lt_min (half_pos A.width_pos) (half_pos B.selected.collar.room.eps_pos))
  have hWidthA : width < A.width := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self A.width_pos))
  have hWidthOld : width < B.selected.collar.room.eps := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self B.selected.collar.room.eps_pos))
  have hInnerG : cthickening width (sphere B.center B.P.plumbing.radius) ⊆ G :=
    (cthickening_mono (min_le_left _ _) _).trans hThick
  obtain ⟨chi,hSmooth,hRange,hSupport,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hG isClosed_cthickening hInnerG
  have hTS : tsupport chi = closure G := by
    change closure (support chi) = closure G
    rw [hSupport]
  have hTSU : tsupport chi ⊆ U := by
    rw [hTS]
    exact hClosureGU
  have hOneInner : ∀ z ∈ cthickening width (sphere B.center B.P.plumbing.radius),chi z = 1 :=
    fun z hz => (hOne z).mp hz
  exact ⟨{
    chi := chi
    smooth := hSmooth
    range_I := fun z => hRange (mem_range_self z)
    compact_tsupport := by rw [hTS];exact hCompactG
    support_caller_annulus := hTSU
    support_isotopy_base := fun z hz =>
      (annular_source_in_actual_bases B V P A (hTSU hz).2).1
    support_old_base := fun z hz =>
      (annular_source_in_actual_bases B V P A (hTSU hz).2).2
    innerWidth := width
    innerWidth_pos := hWidth
    innerWidth_lt := hWidthA
    innerWidth_old_lt := hWidthOld
    one_cthickening := hOneInner
    one_radial := fun u cut hcut =>
      hOneInner _ (actual_radial_in_closed_thickening B width u cut hcut)
  }⟩

theorem footSourceCircleCutoffTarget_holds : footSourceCircleCutoffTarget := by
  intro X _ _ _ _ B V P A W hW hCircleW
  exact produce_foot_source_circle_cutoff B V P A W hW hCircleW

end Poincare4D.ActualFootSourceCircleCutoff
#print axioms Poincare4D.ActualFootSourceCircleCutoff.footSourceCircleCutoffTarget_holds
