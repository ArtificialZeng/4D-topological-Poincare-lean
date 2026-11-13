import WordCoreApprox
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open DS045CantorGapIntervals
open Poincare4D.BingShrinking.Whitehead (Ambient)

def annularWord (P : List Bool → Set (List Step)) (e : List Bool) : Set ↥coreAnnulus := Subtype.val ⁻¹' coreWord P e

theorem coreWord_flip_subset {P} (i : Bool × ℕ) : coreWord P (flipWord i.1 i.2) ⊆ coreAnnulus := by
  intro x hx
  have ht := flip_cell_inside i.1 i.2 (wordPiece_height _ hx)
  have hw := (wordPiece_core _ hx).2
  exact ⟨ht.1,ht.2,hw.trans (by norm_num)⟩

theorem firstChange_compact {P} (hP : IsPathDesign P) (i : Bool × ℕ) :
    IsCompact (annularWord P (flipWord i.1 i.2)) := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  exact compact_nested coreAnnulus (coreWord P _) (coreWord_flip_subset i)
    ((wordPiece_compact hP _).isClosed.preimage continuous_subtype_val).isCompact

theorem firstChange_disjoint {P} : Pairwise (fun i j : Bool × ℕ =>
    Disjoint (annularWord P (flipWord i.1 i.2)) (annularWord P (flipWord j.1 j.2))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.1 (flip_cells_disjoint i j hij) (wordPiece_height _ hx) (wordPiece_height _ hy)

theorem firstChange_locallyFinite {P} : LocallyFinite (fun i : Bool × ℕ => annularWord P (flipWord i.1 i.2)) := by
  let t : ↥coreAnnulus → ↥(Ioo (0 : ℝ) 1) := fun x => ⟨(x.1.1 : Ambient).2.1,x.2.1,x.2.2.1⟩
  have ht : Continuous t := ((continuous_fst.comp continuous_snd).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  exact (flip_cells_locallyFinite.preimage_continuous ht).subset (fun i x hx => wordPiece_height _ hx)

theorem firstChange_saturated {P θ} (M : AlphaCoreModel P θ) (hP : IsPathDesign P) (i : Bool × ℕ) :
    (imageRestriction (firstMap M) coreAnnulus) ⁻¹'
      (imageRestriction (firstMap M) coreAnnulus '' annularWord P (flipWord i.1 i.2)) = annularWord P (flipWord i.1 i.2) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Set.ext_iff.1 (coreWord_saturated M hP _) x.1).1 ⟨y.1,hy,congrArg Subtype.val he⟩
  · exact fun hx => ⟨x,hx,rfl⟩

theorem firstChange_interior {P} (hP : IsPathDesign P) (e : List Bool) {x : ↥coreAnnulus}
    (hx : x ∈ annularWord P e) (hn : (x.1.1 : Ambient) ∈ stage4 P (e.length+1)) :
    x ∈ interior (annularWord P e) := by
  have hi := wordPiece_interior_next hP hx hn
  let f : ↥coreAnnulus → Ambient := fun z => z.1.1
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  exact interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hf) hi

theorem firstChange_injective {P θ} (M : AlphaCoreModel P θ) (hP : IsPathDesign P) :
    Set.InjOn (imageRestriction (firstMap M) coreAnnulus)
      (⋃ i : Bool × ℕ, interior (annularWord P (flipWord i.1 i.2)))ᶜ := by
  intro x hx y hy hxy
  have he : M.π (x.1.1 : Ambient) = M.π (y.1.1 : Ambient) := congrArg (fun z => z.1.1) hxy
  rcases (M.stepOne.2.2.2 _ _).1 he with he | hall
  · exact Subtype.ext (Subtype.ext he)
  · obtain ⟨m,hm⟩ := interior_height_depth (x.1.1 : Ambient).2.1 ⟨x.2.1,x.2.2.1⟩
    obtain ⟨e,p,he,hp,hxe,-⟩ := hall m
    obtain ⟨b,n,w,hw⟩ := hm e he hxe.2
    have hxx : x ∈ annularWord P (flipWord b n) := by
      apply piece_prefix hP (flipWord b n) w
        (show p ∈ P (flipWord b n ++ w) from hw ▸ hp)
      exact hw ▸ hxe
    have hstage : (x.1.1 : Ambient) ∈ stage4 P ((flipWord b n).length+1) := by
      obtain ⟨e',p',he',hp',hxe',-⟩ := hall ((flipWord b n).length+1)
      exact mem_stage4.2 ⟨e',he',p',hp',hxe'⟩
    exact False.elim (hx (mem_iUnion.2 ⟨(b,n),firstChange_interior hP _ hxx hstage⟩))
end Poincare4D.AnnularLayers
