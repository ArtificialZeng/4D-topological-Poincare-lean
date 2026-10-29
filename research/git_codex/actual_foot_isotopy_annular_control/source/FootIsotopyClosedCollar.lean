import FootIsotopyAnnularCore
import CollarRadialParameterCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootIsotopyAnnularControl
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalFootCell ActualOriginalResidualPlumbingOverlap ActualFootProductIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A CLOSED smaller collar with the SAME literal source parameters, all-time
isotopy, K, H and old tube. The original selected collar is retained. -/
structure ClosedFootIsotopyAnnularControl (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V)
    (A : FootIsotopyAnnularControl B V P) where
  eps : ℝ
  eps_pos : 0 < eps
  eps_lt : eps < A.width
  eps_old_lt : eps < B.selected.collar.room.eps
  eta : ℝ
  eta_pos : 0 < eta
  eta_lt : eta < A.radius
  eta_old_lt : eta < B.selected.collar.room.eta
  parameter_agreement : ∀ p : CollarParameters eps eta,
    collarSource B.center B.P.plumbing.radius eps eta p =
      collarSource B.center B.P.plumbing.radius B.selected.collar.room.eps B.selected.collar.room.eta
        (parameterInclusion eps_old_lt.le eta_old_lt.le p)
  source_annulus : ∀ p : CollarParameters eps eta,
    collarSource B.center B.P.plumbing.radius eps eta p ∈
      sourceAnnulus B.center B.P.plumbing.radius A.width ×ˢ ball (0:ℂ) A.radius
  source_domain : ∀ p : CollarParameters eps eta,
    collarSource B.center B.P.plumbing.radius eps eta p ∈ P.base ×ˢ ball (0:ℂ) P.radius
  old_domain : ∀ t ∈ Icc (0:ℝ) 1, ∀ p : CollarParameters eps eta,
    kIsotopy B.selected.product.K B.center (t,collarSource B.center B.P.plumbing.radius eps eta p) ∈
      B.T.base ×ˢ ball (0:ℂ) B.T.radius

theorem produce_closed_foot_isotopy_annular_control (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V)
    (A : FootIsotopyAnnularControl B V P) :
    Nonempty (ClosedFootIsotopyAnnularControl B V P A) := by
  let eps := min (A.width/2) (B.selected.collar.room.eps/2)
  have hEps : 0 < eps := lt_min (half_pos A.width_pos) (half_pos B.selected.collar.room.eps_pos)
  have hWidth : eps < A.width := (min_le_left _ _).trans_lt (half_lt_self A.width_pos)
  have hOldEps : eps < B.selected.collar.room.eps :=
    (min_le_right _ _).trans_lt (half_lt_self B.selected.collar.room.eps_pos)
  let eta := min (A.radius/2) (B.selected.collar.room.eta/2)
  have hEta : 0 < eta := lt_min (half_pos A.radius_pos) (half_pos B.selected.collar.room.eta_pos)
  have hRadius : eta < A.radius := (min_le_left _ _).trans_lt (half_lt_self A.radius_pos)
  have hOldEta : eta < B.selected.collar.room.eta :=
    (min_le_right _ _).trans_lt (half_lt_self B.selected.collar.room.eta_pos)
  have hSource : ∀ p : CollarParameters eps eta,
      collarSource B.center B.P.plumbing.radius eps eta p ∈
        sourceAnnulus B.center B.P.plumbing.radius A.width ×ˢ ball (0:ℂ) A.radius := by
    intro p
    refine ⟨?_,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2.property).trans_lt hRadius)⟩
    apply mem_thickening_iff.mpr
    refine ⟨B.center+B.P.plumbing.radius*(p.1:ℂ),
      footCircle_sphere B.center B.P.plumbing.radius_pos p.1,?_⟩
    change dist (B.center+(B.P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ))
      (B.center+B.P.plumbing.radius*(p.1:ℂ)) < A.width
    rw [collar_radial_distance]
    exact (abs_le.mpr p.2.1.property).trans_lt hWidth
  exact ⟨{
    eps := eps, eps_pos := hEps, eps_lt := hWidth, eps_old_lt := hOldEps
    eta := eta, eta_pos := hEta, eta_lt := hRadius, eta_old_lt := hOldEta
    parameter_agreement := fun _ => rfl
    source_annulus := hSource
    source_domain := fun p => A.source_subset (hSource p)
    old_domain := fun t ht p => A.old_domain t ht (hSource p)
  }⟩

end Poincare4D.ActualFootIsotopyAnnularControl
#print axioms Poincare4D.ActualFootIsotopyAnnularControl.produce_closed_foot_isotopy_annular_control
