import H3XBandSphere
import H3XAugmentedSlide

/-! The literal same-triad re-export left after gluing a clean band.
This does not assume a new handle presentation exists. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {i : ℕ} {M : DMatrix (B := B) i}

private def boundaryDisk (θ : SlideCircle) : SlideDisk := ⟨θ.val, θ.property.le⟩
private def clippedDisk : Set SlideDisk :=
  {p | p.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1}

/-- The rim, wall and cap placement in the actual marked middle. -/
structure MarkedBeltPatch (S : PassPresentation (B := B) i M)
    (e : TransvectionStruct (DIndex (B := B) i) ℤ) where
  parallel : C(Sphere2, S.passed.middle)
  in_marked_tube : ∃ z,
    (∀ x, parallel x = S.passed.descending_tube (Fin.cast S.three_eq.symm e.i) (x,z)) ∧
      z.val ≠ 0
  movingDisk : C(SlideDisk, Sphere2)
  copyDisk : C(SlideDisk, Sphere2)
  movingDisk_emb : IsEmbedding movingDisk
  copyDisk_emb : IsEmbedding copyDisk
  annulus : C(SlideCircle × unitInterval, S.passed.middle)
  annulus_emb : IsEmbedding annulus
  first_boundary : ∀ θ, (annulus (θ,0)).val = S.descendingVal e.j (movingDisk (boundaryDisk θ))
  second_boundary : ∀ θ, annulus (θ,1) = parallel (copyDisk (boundaryDisk θ))
  patch : BeltPatch S.passed.middle
  patch_clean : CleanBeltPatch patch
  left_carrier : Subtype.val '' range patch.left =
    S.descendingVal e.j '' ((movingDisk '' clippedDisk)ᶜ)
  right_carrier : Subtype.val '' range patch.right =
    (fun x => (parallel x).val) '' ((copyDisk '' clippedDisk)ᶜ)
  wall_carrier : Subtype.val '' range patch.wall = Subtype.val '' range annulus

variable {S : PassPresentation (B := B) i M}
  {e : TransvectionStruct (DIndex (B := B) i) ℤ}

/-- C3/C4 supplier. Re-export the already constructed belt on the same
triad, keeping the other marks and proving the elementary boundary. -/
structure GluedBeltExport (G : MarkedBeltPatch S e) where
  exportData : PassPresentation (B := B) i (M * e.toMatrix)
  moving_carrier : range (exportData.descendingVal e.j) = Subtype.val '' range G.patch.sphere
  untouched : ∀ k, k ≠ e.j → ∀ x, exportData.descendingVal k x = S.descendingVal k x

def SameTriadGluedExportLeaf (G : MarkedBeltPatch S e) : Prop :=
  Nonempty (GluedBeltExport G)

theorem MarkedBeltPatch.embedded (G : MarkedBeltPatch S e) :
    IsClosedEmbedding G.patch.sphere :=
  G.patch.sphere_embedded G.patch_clean

def GluedBeltExport.geometry {G : MarkedBeltPatch S e} (P₀ : GluedBeltExport G) :
    SlideBandGeometry S e P₀.exportData where
  parallel := G.parallel
  in_marked_tube := G.in_marked_tube
  movingDisk := G.movingDisk
  copyDisk := G.copyDisk
  movingDisk_emb := G.movingDisk_emb
  copyDisk_emb := G.copyDisk_emb
  annulus := G.annulus
  annulus_emb := G.annulus_emb
  first_boundary := G.first_boundary
  second_boundary := G.second_boundary
  result_carrier := by
    rw [P₀.moving_carrier, G.patch.sphere_range]
    simp only [image_union]
    rw [G.left_carrier, G.right_carrier, G.wall_carrier]
    ac_rfl

theorem band_slide_of_glued_export (G : MarkedBeltPatch S e)
    (h : SameTriadGluedExportLeaf G) : BandSlideLeaf S e := by
  obtain ⟨P₀⟩ := h
  exact ⟨P₀.exportData, ⟨P₀.geometry⟩, P₀.untouched⟩

/-- Actual signed hit transport on the new re-export. The two clean surviving
caps and the parallel-copy intersection transport are the intended producers. -/
def GeometricHitTransportLeaf {a : H3aCertificateR3 T} (H : OrientedBeltHits a S)
    {G : MarkedBeltPatch S e} (P₀ : GluedBeltExport G) : Prop :=
  ∃ K : OrientedBeltHits a P₀.exportData, Nonempty (SignedSlideSplit H.table K.table e)

theorem certified_step_of_glued_export {a : H3aCertificateR3 T}
    {H : OrientedBeltHits a S} {G : MarkedBeltPatch S e}
    (P₀ : GluedBeltExport G) (h : GeometricHitTransportLeaf H P₀) :
    Nonempty (CertifiedBandStep H e) := by
  obtain ⟨K, ⟨s⟩⟩ := h
  exact ⟨⟨P₀.exportData, P₀.geometry, P₀.untouched, K, s⟩⟩

#print axioms MarkedBeltPatch.embedded
#print axioms band_slide_of_glued_export
#print axioms certified_step_of_glued_export
end Poincare4D.H3X
