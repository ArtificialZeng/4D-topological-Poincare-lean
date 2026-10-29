import AttachingCollarGeometryCore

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

omit [T2Space X]

lemma collar_normalized_tangent_norm (p : CollarParameters L.eps L.eta) :
    ‖(outputNormalization right (P.plumbing.normalForm.chart
      (actualCollarMap K L.eps L.eta p))).1‖=P.plumbing.radius+(p.2.1:ℝ) := by
  rw [collar_normalized_identity P A E K Q O L p]
  simpa using collar_radial_norm (0:ℂ) P.plumbing.radius (p.2.1:ℝ)
    (L.radial_pos _ p.2.1.property) p.1

lemma collar_radial_recovery (p : CollarParameters L.eps L.eta) :
    ‖(outputNormalization right (P.plumbing.normalForm.chart
      (actualCollarMap K L.eps L.eta p))).1‖-P.plumbing.radius=(p.2.1:ℝ) := by
  rw [collar_normalized_tangent_norm P A E K Q O L p]
  ring

lemma collar_circle_recovery (p : CollarParameters L.eps L.eta) :
    (outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K L.eps L.eta p))).1 /
      (‖(outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K L.eps L.eta p))).1‖:ℂ)
      =(p.1:ℂ) := by
  rw [collar_normalized_tangent_norm P A E K Q O L p,collar_normalized_identity P A E K Q O L p]
  change ((P.plumbing.radius:ℂ)+(p.2.1:ℝ))*(p.1:ℂ)/((P.plumbing.radius+(p.2.1:ℝ):ℝ):ℂ)=(p.1:ℂ)
  rw [←Complex.ofReal_add]
  have hnz : ((P.plumbing.radius+(p.2.1:ℝ):ℝ):ℂ)≠0 :=
    by exact_mod_cast (L.radial_pos _ p.2.1.property).ne'
  field_simp

lemma collar_normal_recovery (p : CollarParameters L.eps L.eta) :
    (centerNormal E).symm
      (outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K L.eps L.eta p))).2
      =p.2.2.val := by
  rw [collar_normalized_identity P A E K Q O L p]
  exact (centerNormal E).symm_apply_apply p.2.2.val

lemma collar_parameter_left (p : CollarParameters L.eps L.eta) :
    standardFootInverse E (actualAnnularCoordinate right P.plumbing.normalForm.chart F.H
      (K.K (collarSource center P.plumbing.radius L.eps L.eta p)))=
      collarSource center P.plumbing.radius L.eps L.eta p :=
  O.parameter_left _ (L.source_overlap p)

lemma collar_parameter_right (p : CollarParameters L.eps L.eta) :
    K.K (standardFootInverse E (actualAnnularCoordinate right P.plumbing.normalForm.chart F.H
      (K.K (collarSource center P.plumbing.radius L.eps L.eta p))))=
      K.K (collarSource center P.plumbing.radius L.eps L.eta p) :=
  O.parameter_right _ (mem_image_of_mem _ (L.source_overlap p))

end Poincare4D.ActualOriginalAttachingCollar
