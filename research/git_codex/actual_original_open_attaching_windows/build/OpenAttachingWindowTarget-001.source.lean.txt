import OriginalFiniteCollarForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

abbrev BundleCollar (B : CollarBundle X) := TwoSidedAttachingCollar B.P B.selected.annular
  B.selected.foot B.selected.product B.selected.cell B.selected.overlap

def normalizedWindowChart (B : CollarBundle X) (y : X) : ℂ × ℂ :=
  outputNormalization B.side (B.P.plumbing.normalForm.chart y)

def closedAttachingWindow (B : CollarBundle X) (c : BundleCollar B) : Set X :=
  {y | y∈B.P.plumbing.normalForm.chart.source ∧
    |‖(normalizedWindowChart B y).1‖-B.P.plumbing.radius|≤c.room.eps ∧
    ‖(centerNormal B.selected.foot).symm (normalizedWindowChart B y).2‖≤c.room.eta}

def openAttachingWindow (B : CollarBundle X) (c : BundleCollar B) : Set X :=
  {y | y∈B.P.plumbing.normalForm.chart.source ∧
    |‖(normalizedWindowChart B y).1‖-B.P.plumbing.radius|<c.room.eps ∧
    ‖(centerNormal B.selected.foot).symm (normalizedWindowChart B y).2‖<c.room.eta}

abbrev OpenWindowParameters (eps eta : ℝ) := Circle × (Ioo (-eps) eps) × (ball (0:ℂ) eta)

def strictToClosed {eps eta : ℝ} (p : OpenWindowParameters eps eta) : CollarParameters eps eta :=
  (p.1,⟨p.2.1.val,⟨p.2.1.property.1.le,p.2.1.property.2.le⟩⟩,
    ⟨p.2.2.val,ball_subset_closedBall p.2.2.property⟩)

def strictWindowMap (B : CollarBundle X) (c : BundleCollar B) :
    OpenWindowParameters c.room.eps c.room.eta → X :=
  fun p => bundleMap B c.room.eps c.room.eta (strictToClosed p)

/-- EXACT same-cut physical closed range, actual AMBIENT open window, genuine
explicit-inverse Homeomorph and full ambient closure recognition. -/
structure AttachingWindowRecognition (B : CollarBundle X) (c : BundleCollar B) where
  closed_range : range (bundleMap B c.room.eps c.room.eta)=closedAttachingWindow B c
  strict_range : range (strictWindowMap B c)=openAttachingWindow B c
  ambient_open : IsOpen (openAttachingWindow B c)
  homeomorph : OpenWindowParameters c.room.eps c.room.eta ≃ₜ openAttachingWindow B c
  homeomorph_apply : ∀ p,(homeomorph p).val=strictWindowMap B c p
  inverse_circle : ∀ y : openAttachingWindow B c,((homeomorph.symm y).1:ℂ)=
    (normalizedWindowChart B y.val).1/(‖(normalizedWindowChart B y.val).1‖:ℂ)
  inverse_radial : ∀ y : openAttachingWindow B c,((homeomorph.symm y).2.1:ℝ)=
    ‖(normalizedWindowChart B y.val).1‖-B.P.plumbing.radius
  inverse_normal : ∀ y : openAttachingWindow B c,((homeomorph.symm y).2.2:ℂ)=
    (centerNormal B.selected.foot).symm (normalizedWindowChart B y.val).2
  open_embedding : IsOpenEmbedding (strictWindowMap B c)
  core_inside : range (bundleCore B)⊆openAttachingWindow B c
  closure_eq : closure (openAttachingWindow B c)=closedAttachingWindow B c
  compact_closed : IsCompact (closedAttachingWindow B c)
  physical_side : ∀ p : OpenWindowParameters c.room.eps c.room.eta,
    strictWindowMap B c p∈mixedCell B.P ↔ (p.2.1:ℝ)≤0
  physical_frontier : ∀ p : OpenWindowParameters c.room.eps c.room.eta,
    strictWindowMap B c p∈frontier (mixedCell B.P) ↔ (p.2.1:ℝ)=0
  native_chart_mark : ∀ p : OpenWindowParameters c.room.eps c.room.eta,
    B.P.plumbing.normalForm.chart (strictWindowMap B c p)=
      (outputNormalization B.side).symm
        (((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ),centerNormal B.selected.foot p.2.2.val)
  original_zero_mark : ∀ (u : Circle) (t : Ioo (-c.room.eps) c.room.eps),
    strictWindowMap B c (u,t,⟨0,mem_ball_self c.room.eta_pos⟩)=
      B.d (B.center+(B.P.plumbing.radius+(t:ℝ))*(u:ℂ))
  parameter_left : ∀ p : OpenWindowParameters c.room.eps c.room.eta,
    standardFootInverse B.selected.foot
      (actualAnnularCoordinate B.side B.P.plumbing.normalForm.chart B.F.H
        (B.selected.product.K (collarSource B.center B.P.plumbing.radius c.room.eps c.room.eta (strictToClosed p))))=
      collarSource B.center B.P.plumbing.radius c.room.eps c.room.eta (strictToClosed p)

def attachingWindowRecognitionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (B : CollarBundle X) (c : BundleCollar B),Nonempty (AttachingWindowRecognition B c)

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.attachingWindowRecognitionTarget
