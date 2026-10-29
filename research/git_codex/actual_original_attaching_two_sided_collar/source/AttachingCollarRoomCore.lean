import CollarRadialParameterCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAttachingCollar
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] in
/-- Actual uniform CLOSED radial product in both the SAME old domains. Strict
compatible cuts are chosen from the TWO old certificates, neither is replaced. -/
theorem produce_attaching_collar_room
    {f g d : ℂ → X} {A B S R : Set ℂ} {U : Set X} {x y center : ℂ} {q : X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U} {right : Bool}
    (P : IsolatedMixedPlumbing f g A B x y q)
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K) :
    Nonempty (AttachingCollarRoom P A E K Q O) := by
  let eps := min (O.width/2) (P.plumbing.radius/2)
  have hEps : 0<eps := lt_min (half_pos O.width_pos) (half_pos P.plumbing.radius_pos)
  have hWidth : eps<O.width := (min_le_left _ _).trans_lt (half_lt_self O.width_pos)
  have hR : eps<P.plumbing.radius := (min_le_right _ _).trans_lt (half_lt_self P.plumbing.radius_pos)
  let eta := min (Q.delta/2) (O.radius/2)
  have hEta : 0<eta := lt_min (half_pos Q.delta_pos) (half_pos O.radius_pos)
  have hCut : eta<Q.delta := (min_le_left _ _).trans_lt (half_lt_self Q.delta_pos)
  have hOld : eta<O.radius := (min_le_right _ _).trans_lt (half_lt_self O.radius_pos)
  have hRoom : ∀ p : CollarParameters eps eta,
      collarSource center P.plumbing.radius eps eta p∈
        sourceAnnulus center P.plumbing.radius O.width ×ˢ ball (0:ℂ) O.radius := by
    intro p
    refine ⟨?_,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2.property).trans_lt hOld)⟩
    apply mem_thickening_iff.mpr
    refine ⟨center+P.plumbing.radius*(p.1:ℂ),footCircle_sphere center P.plumbing.radius_pos p.1,?_⟩
    change dist (center+(P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ))
      (center+P.plumbing.radius*(p.1:ℂ))<O.width
    rw [collar_radial_distance]
    exact (abs_le.mpr p.2.1.property).trans_lt hWidth
  refine ⟨{
    eps := eps
    eps_pos := hEps
    eps_lt_r := hR
    eps_lt_width := hWidth
    eta := eta
    eta_pos := hEta
    eta_lt_cut := hCut
    eta_lt_overlap := hOld
    radial_pos := by intro t ht;linarith [ht.1]
    source_overlap := hRoom
    source_cut := fun p => ⟨(O.source_subset (hRoom p)).1,
      closedBall_subset_closedBall hCut.le p.2.2.property⟩
    source_domain := fun p => O.source_subset (hRoom p)
    old_domain := fun p => O.old_domain (hRoom p)
    strict_normal := fun w hw => Q.normal_bound w (closedBall_subset_closedBall hCut.le hw) }⟩

theorem attachingCollarRoomTarget_holds : attachingCollarRoomTarget := by
  intro X _ _ _ _ f g d A B S R U x y center q P F T right A E K Q O
  exact produce_attaching_collar_room P A E K Q O

end Poincare4D.ActualOriginalAttachingCollar
#print axioms Poincare4D.ActualOriginalAttachingCollar.attachingCollarRoomTarget_holds
