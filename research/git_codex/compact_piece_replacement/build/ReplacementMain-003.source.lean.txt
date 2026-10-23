import ReplacementTools
import ReplacementRawType
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CompactPieceReplacement
open Set Topology

theorem compactPieceReplacementTarget_holds : compactPieceReplacementTarget := by
  classical
  intro X _ _ Z L O hZ hLZ hO hOZ J hfix
  let Y : Set X := Zᶜ ∪ L
  let LY : Set Y := {y | y.val ∈ L}
  let F : X → X := pieceMap Z (fun z => (J z).val) id
  let B : Y → X := pieceMap LY
    (fun y => (J.symm ⟨y.val.val, y.property⟩).val) Subtype.val
  have hF (x : X) : F x ∈ Y := by
    by_cases hx : x ∈ Z
    · exact Or.inr (by simpa only [F, pieceMap_mem hx] using (J ⟨x,hx⟩).property)
    · exact Or.inl (by
        change F x ∉ Z
        simpa only [F, pieceMap_not_mem hx, id_eq] using hx)
  have hFon (z : Z) : F z.val = (J z).val :=
    pieceMap_mem (f := fun z => (J z).val) (g := id) z.property
  have hFoff (x : X) (hx : x ∉ Z) : F x = x :=
    pieceMap_not_mem (f := fun z => (J z).val) (g := id) hx
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let : CompactSpace L := J.compactSpace
  have hLc : IsClosed L := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace L)).isClosed
  have hsymm (y : L) (hy : y.val ∉ O) : (J.symm y).val = y.val := by
    have hj : J ⟨y.val, hLZ y.property⟩ = y := Subtype.ext (hfix _ hy)
    simpa only [Homeomorph.symm_apply_apply] using
      (congrArg (fun q : L => (J.symm q).val) hj).symm
  have hFc : Continuous F := continuous_pieceMap hZ.isClosed hO hOZ
    (fun z => (J z).val) id (continuous_subtype_val.comp J.continuous) continuous_id hfix
  have hBc : Continuous B := by
    apply continuous_pieceMap (hLc.preimage continuous_subtype_val)
      (hO.preimage continuous_subtype_val)
    · intro y hy
      rcases y.property with hn | hl
      · exact False.elim (hn (hOZ hy))
      · exact hl
    · exact continuous_subtype_val.comp (J.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    · exact continuous_subtype_val
    · intro y hy
      exact hsymm ⟨y.val.val, y.property⟩ hy
  have hleft (x : X) : B ⟨F x, hF x⟩ = x := by
    by_cases hx : x ∈ Z
    · have hfL : (⟨F x, hF x⟩ : Y) ∈ LY := by
        show F x ∈ L
        simpa only [F, pieceMap_mem hx] using (J ⟨x,hx⟩).property
      change pieceMap LY _ _ _ = x
      rw [pieceMap_mem hfL]
      have he : (⟨F x, hfL⟩ : L) = J ⟨x,hx⟩ := Subtype.ext (hFon ⟨x,hx⟩)
      change (J.symm ⟨F x,hfL⟩).val = x
      rw [he, Homeomorph.symm_apply_apply]
    · have hfL : (⟨F x, hF x⟩ : Y) ∉ LY := by
        intro h
        have hxL : x ∈ L := by simpa only [LY, mem_ofPred_eq, F, pieceMap_not_mem hx, id_eq] using h
        exact hx (hLZ hxL)
      change pieceMap LY _ _ _ = x
      rw [pieceMap_not_mem hfL]
      exact hFoff x hx
  have hright (y : Y) : F (B y) = y.val := by
    by_cases hy : y.val ∈ L
    · have hyL : y ∈ LY := hy
      have hb : B y = (J.symm ⟨y.val,hy⟩).val := pieceMap_mem hyL
      rw [hb]
      change pieceMap Z _ _ _ = y.val
      rw [pieceMap_mem (J.symm ⟨y.val,hy⟩).property]
      exact congrArg (fun q : L => q.val) (J.apply_symm_apply ⟨y.val,hy⟩)
    · have hyL : y ∉ LY := hy
      have hyZ : y.val ∉ Z := by
        rcases y.property with hn | hl
        · exact hn
        · exact False.elim (hy hl)
      have hb : B y = y.val := pieceMap_not_mem hyL
      rw [hb]
      exact pieceMap_not_mem hyZ
  let K : X ≃ₜ Y :=
    { toFun := fun x => ⟨F x,hF x⟩
      invFun := B
      left_inv := hleft
      right_inv := fun y => Subtype.ext (hright y)
      continuous_toFun := hFc.subtype_mk _
      continuous_invFun := hBc }
  exact ⟨K, fun z => hFon z, fun x hx => hFoff x hx⟩

theorem compactPieceReplacement_raw : rawCompactPieceReplacementTarget :=
  compactPieceReplacementTarget_holds
#print axioms compactPieceReplacementTarget_holds
end Poincare4D.CompactPieceReplacement
