import OriginalFootCellForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAttachingCollar
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {f g d : ℂ → X} {A B S R : Set ℂ} {U : Set X}
  {x y center : ℂ} {q : X} {F : FullDiskNormalFamily d S}
  {T : SubcoreTube F R U} {right : Bool}

abbrev CollarParameters (eps eta : ℝ) := Circle × (Icc (-eps) eps) × (closedBall (0:ℂ) eta)

def collarSource (center : ℂ) (r eps eta : ℝ) (p : CollarParameters eps eta) : ℂ × ℂ :=
  (center+(r+(p.2.1:ℝ))*(p.1:ℂ),p.2.2.val)

def actualCollarMap {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {r coordRadius : ℝ}
    {E : FullFootNormalData F e N center r coordRadius right}
    (K : FootProductReparam E) (eps eta : ℝ) : CollarParameters eps eta → X :=
  fun p => F.H (K.K (collarSource center r eps eta p))

/-- Compatible STRICT cuts below BOTH previously chosen normal cuts; actual
closed radial product enters SAME K-domain and SAME old residual tube domain. -/
structure AttachingCollarRoom (P : IsolatedMixedPlumbing f g A B x y q)
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K) where
  eps : ℝ
  eps_pos : 0<eps
  eps_lt_r : eps<P.plumbing.radius
  eps_lt_width : eps<O.width
  eta : ℝ
  eta_pos : 0<eta
  eta_lt_cut : eta<Q.delta
  eta_lt_overlap : eta<O.radius
  radial_pos : ∀ t∈Icc (-eps) eps,0<P.plumbing.radius+t
  source_overlap : ∀ p : CollarParameters eps eta,
    collarSource center P.plumbing.radius eps eta p∈
      sourceAnnulus center P.plumbing.radius O.width ×ˢ ball (0:ℂ) O.radius
  source_cut : ∀ p : CollarParameters eps eta,
    collarSource center P.plumbing.radius eps eta p∈cutSource K Q.delta
  source_domain : ∀ p : CollarParameters eps eta,
    collarSource center P.plumbing.radius eps eta p∈K.base ×ˢ ball (0:ℂ) K.radius
  old_domain : ∀ p : CollarParameters eps eta,
    K.K (collarSource center P.plumbing.radius eps eta p)∈T.base ×ˢ ball (0:ℂ) T.radius
  strict_normal : ∀ w∈closedBall (0:ℂ) eta,‖centerNormal E w‖<P.plumbing.radius

/-- Real entire compact TWO-SIDED marked collar of SAME physical cell,
including exact actual side/frontier and explicit parameter recovery. -/
structure TwoSidedAttachingCollar (P : IsolatedMixedPlumbing f g A B x y q)
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K) where
  room : AttachingCollarRoom P A E K Q O
  embedding : IsEmbedding (actualCollarMap K room.eps room.eta)
  compact : IsCompact (range (actualCollarMap K room.eps room.eta))
  chart_identity : ∀ p : CollarParameters room.eps room.eta,
    P.plumbing.normalForm.chart (actualCollarMap K room.eps room.eta p)=
      (outputNormalization right).symm
        (((P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ),centerNormal E p.2.2.val)
  zero_core : ∀ (u : Circle) (t : Icc (-room.eps) room.eps),
    actualCollarMap K room.eps room.eta (u,t,⟨0,mem_closedBall_self room.eta_pos.le⟩)=
      d (center+(P.plumbing.radius+(t:ℝ))*(u:ℂ))
  old_torus_mark : ∀ (u : Circle) (w : closedBall (0:ℂ) room.eta),
    actualCollarMap K room.eps room.eta
      (u,⟨0,⟨neg_nonpos.mpr room.eps_pos.le,room.eps_pos.le⟩⟩,w)=
      markedFootMap K Q.delta (u,⟨w.val,closedBall_subset_closedBall room.eta_lt_cut.le w.property⟩)
  cell_iff : ∀ p : CollarParameters room.eps room.eta,
    actualCollarMap K room.eps room.eta p∈mixedCell P ↔ (p.2.1:ℝ)≤0
  frontier_iff : ∀ p : CollarParameters room.eps room.eta,
    actualCollarMap K room.eps room.eta p∈frontier (mixedCell P) ↔ (p.2.1:ℝ)=0
  frontier_range : range (actualCollarMap K room.eps room.eta) ∩ frontier (mixedCell P)=
    range (markedFootMap K room.eta)
  radial_recovery : ∀ p : CollarParameters room.eps room.eta,
    ‖(outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K room.eps room.eta p))).1‖
      -P.plumbing.radius=(p.2.1:ℝ)
  circle_recovery : ∀ p : CollarParameters room.eps room.eta,
    (outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K room.eps room.eta p))).1 /
      (‖(outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K room.eps room.eta p))).1‖:ℂ)
      =(p.1:ℂ)
  normal_recovery : ∀ p : CollarParameters room.eps room.eta,
    (centerNormal E).symm
      (outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K room.eps room.eta p))).2
      =p.2.2.val
  parameter_left : ∀ p : CollarParameters room.eps room.eta,
    standardFootInverse E (actualAnnularCoordinate right P.plumbing.normalForm.chart F.H
      (K.K (collarSource center P.plumbing.radius room.eps room.eta p)))=
      collarSource center P.plumbing.radius room.eps room.eta p
  parameter_right : ∀ p : CollarParameters room.eps room.eta,
    K.K (standardFootInverse E (actualAnnularCoordinate right P.plumbing.normalForm.chart F.H
      (K.K (collarSource center P.plumbing.radius room.eps room.eta p))))=
      K.K (collarSource center P.plumbing.radius room.eps room.eta p)

def attachingCollarRoomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g d : ℂ → X) (A B S R : Set ℂ) (U : Set X) (x y center : ℂ) (q : X)
    (P : IsolatedMixedPlumbing f g A B x y q) (F : FullDiskNormalFamily d S)
    (T : SubcoreTube F R U) (right : Bool)
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K),
    Nonempty (AttachingCollarRoom P A E K Q O)

def twoSidedAttachingCollarTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g d : ℂ → X) (A B S R : Set ℂ) (U : Set X) (x y center : ℂ) (q : X)
    (P : IsolatedMixedPlumbing f g A B x y q) (F : FullDiskNormalFamily d S)
    (T : SubcoreTube F R U) (right : Bool)
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right)
    (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K),
    Nonempty (TwoSidedAttachingCollar P A E K Q O)

end Poincare4D.ActualOriginalAttachingCollar
#print axioms Poincare4D.ActualOriginalAttachingCollar.attachingCollarRoomTarget
#print axioms Poincare4D.ActualOriginalAttachingCollar.twoSidedAttachingCollarTarget
