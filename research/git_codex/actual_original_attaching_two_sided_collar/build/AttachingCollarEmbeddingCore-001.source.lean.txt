import AttachingCollarRoomCore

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
variable {f g d : ℂ → X} {A B S R : Set ℂ} {U : Set X} {x y center : ℂ} {q : X}
  {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U} {right : Bool}
  (P : IsolatedMixedPlumbing f g A B x y q)
  (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius right)
  (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius right)
  (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K)
  (L : AttachingCollarRoom P A E K Q O)

omit [T2Space X] in
lemma actual_collar_continuous : Continuous (actualCollarMap K L.eps L.eta) :=
  (ambient_product_continuous P E K).comp_continuous
    (collarSource_continuous center P.plumbing.radius L.eps L.eta) L.source_domain

omit [T2Space X] in
lemma actual_collar_injective : Injective (actualCollarMap K L.eps L.eta) := by
  intro p q h
  exact collarSource_injective center P.plumbing.radius L.eps L.eta L.radial_pos
    (ambient_product_injOn P E K (L.source_domain p) (L.source_domain q) h)

lemma actual_collar_embedding : IsEmbedding (actualCollarMap K L.eps L.eta) :=
  ((actual_collar_continuous P A E K Q O L).isClosedEmbedding
    (actual_collar_injective P A E K Q O L)).isEmbedding

omit [T2Space X] in
lemma actual_collar_compact : IsCompact (range (actualCollarMap K L.eps L.eta)) :=
  isCompact_range (actual_collar_continuous P A E K Q O L)

end Poincare4D.ActualOriginalAttachingCollar
