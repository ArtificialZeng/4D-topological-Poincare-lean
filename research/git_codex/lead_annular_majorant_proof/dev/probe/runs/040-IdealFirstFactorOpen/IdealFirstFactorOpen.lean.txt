import FirstChangeSupports
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

theorem stepOne_annular {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) :
    MajorantNearHomeomorphismRel (imageRestriction (firstMap M) coreAnnulus) (Subtype.val ⁻¹' coreFixed) := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hP : IsPathDesign P := hA.1
  let T : Bool × ℕ → Set ↥coreAnnulus := fun i => annularWord P (flipWord i.1 i.2)
  have happrox : ∀ i δ, 0 < δ → ∃ e : ↥(T i) ≃ₜ
      ↥(imageRestriction (firstMap M) coreAnnulus '' T i),
      (∀ x : ↥(T i), dist (imageRestriction (firstMap M) coreAnnulus x) (e x).val < δ) ∧
      ∀ x : ↥(T i), (x : ↥coreAnnulus) ∈ frontier (T i) → (e x).val = imageRestriction (firstMap M) coreAnnulus x := by
    intro i δ hδ
    obtain ⟨e,he,hfix⟩ := nested_approx (firstMap M) coreAnnulus (coreWord P (flipWord i.1 i.2))
      (coreWord_flip_subset i) {x : ↥coreK | (x : Ambient) ∉ stage4 P ((flipWord i.1 i.2).length+1)}
      (coreWord_approx M hA _) δ hδ
    refine ⟨e,he,fun x hx => hfix x ?_⟩
    intro hn
    have hi := firstChange_interior hP _ x.2 hn
    exact (disjoint_left.1 disjoint_interior_frontier hi hx)
  have hp := imageRestriction_proper (firstMap M) (firstMap_continuous M).isProperMap
    coreAnnulus (factor_saturations M hA).1
  apply majorant_mono (imageRestriction (firstMap M) coreAnnulus) (B := (⋃ i, interior (T i))ᶜ) ?_
    (paste_compact_pieces _ hp (imageRestriction_surj _ _) T (firstChange_compact hP)
      firstChange_locallyFinite firstChange_disjoint (firstChange_saturated M hP)
      (firstChange_injective M hP) happrox)
  intro x hx hi
  obtain ⟨i,hi⟩ := mem_iUnion.1 hi
  have hw : x ∈ T i := interior_subset hi
  exact hx (wordPiece_core _ hw)
end Poincare4D.AnnularLayers
