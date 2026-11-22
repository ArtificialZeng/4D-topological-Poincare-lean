import R10FClosedRimR42
import R10FDesignSupportR42

/-! The fixed closed seam restricts exactly to the accepted open design. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Function

namespace Poincare4D.R10F.R42

open IdealDesign IdealHandleModel ActualAlphaDesign

theorem openRepresentative_not_rim {S : CantorTreeCode} (a : designCarrier S) :
    openRepresentative a ∉ closedRim S := a.val.2.2.ne

theorem openRepresentative_range (S : CantorTreeCode) :
    range (openRepresentative (S := S)) = (closedRim S)ᶜ := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    exact openRepresentative_not_rim x
  · intro ha
    have hclosed : IsClosed {z : ℂ × ℂ | ‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 4} :=
      (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)
    have hbounds : ‖a.val.1‖ ≤ 4 ∧ ‖a.val.2‖ ≤ 4 :=
      closure_minimal (show Subtype.val '' designCarrier S ⊆ _ by
        rintro _ ⟨z,_,rfl⟩; exact ⟨z.2.1,z.2.2.le⟩) hclosed a.property
    let z : Handle := ⟨a.val,hbounds.1,lt_of_le_of_ne hbounds.2 ha⟩
    have hz : z ∈ closure (designCarrier S) := by
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact a.property
    have hc : IsClosed (designCarrier S) :=
      (isOpen_interior.union (isOpen_iUnion fun _ =>
        isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior)).isClosed_compl
    exact ⟨⟨z,hc.closure_eq ▸ hz⟩,rfl⟩

theorem openRepresentative_openEmbedding (S : CantorTreeCode) :
    IsOpenEmbedding (openRepresentative (S := S)) := by
  refine ⟨?_,?_⟩
  · have h : IsEmbedding ((Subtype.val : ClosedCarrier S → ℂ × ℂ) ∘ openRepresentative) :=
      by
        change IsEmbedding ((Subtype.val : Handle → ℂ × ℂ) ∘
          (Subtype.val : designCarrier S → Handle))
        exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact IsEmbedding.subtypeVal.of_comp_iff.mp h
  · rw [openRepresentative_range]
    exact (isClosed_eq continuous_subtype_val.snd.norm continuous_const).isOpen_compl

theorem closed_wh_on_open {S : CantorTreeCode} {a b : designCarrier S}
    (h : closedDesignWhGen S (openRepresentative a) (openRepresentative b)) :
    designWhGen S a b := by
  obtain ⟨X,Y,hXY,hX,hY⟩ := h
  have hXh : X.val.2.1 < 1 := lt_of_le_of_ne X.2.2.1 (fun h =>
    openRepresentative_not_rim a (by
      change ‖(openRepresentative a).val.2‖ = 4
      rw [hX]
      exact (closedDesignChart_rim_iff X).mpr h))
  have hYh : Y.val.2.1 < 1 := lt_of_le_of_ne Y.2.2.1 (fun h =>
    openRepresentative_not_rim b (by
      change ‖(openRepresentative b).val.2‖ = 4
      rw [hY]
      exact (closedDesignChart_rim_iff Y).mpr h))
  obtain ⟨w,p,_,_,hx,hy⟩ := hXY 0
  have hx4 : ‖X.val.2.2‖ < 4 := (piece4_subset_coreU w p hx).2.trans (by norm_num)
  have hy4 : ‖Y.val.2.2‖ < 4 := (piece4_subset_coreU w p hy).2.trans (by norm_num)
  exact ⟨⟨X,X.2.1,hXh,hx4⟩,⟨Y,Y.2.1,hYh,hy4⟩,hXY,Subtype.ext hX,Subtype.ext hY⟩

theorem includeDesign_injective (S : CantorTreeCode) (hP : IsPathDesign (pathDesignOf S)) :
    Injective (includeDesign S) := by
  have propagate {x y : ClosedCarrier S} (h : Relation.EqvGen (closedDesignWhGen S) x y) :
      ∀ (a b : designCarrier S), openRepresentative a = x → openRepresentative b = y →
        designProjection S a = designProjection S b := by
    induction h with
    | rel x y h =>
      intro a b ha hb
      exact Quot.sound (closed_wh_on_open (ha.symm ▸ hb.symm ▸ h))
    | refl x =>
      intro a b ha hb
      exact congrArg _ ((openRepresentative_openEmbedding S).injective (ha.trans hb.symm))
    | symm x y _ ih =>
      intro a b ha hb
      exact (ih b a hb ha).symm
    | trans x y z hxy _ ih₁ ih₂ =>
      intro a b ha hb
      have hy : y ∉ closedRim S := by
        have he := closedProjection_rim_saturated S hP (Quotient.sound hxy)
        exact fun hy => openRepresentative_not_rim a (ha ▸ he.mpr hy)
      obtain ⟨m,hm⟩ : y ∈ range (openRepresentative (S := S)) :=
        (openRepresentative_range S).symm ▸ hy
      exact (ih₁ a m ha hm).trans (ih₂ m b hm hb)
  rintro ⟨a⟩ ⟨b⟩ h
  exact propagate (Quotient.exact h) a b rfl rfl

theorem includeDesign_openEmbedding (S : CantorTreeCode) (hP : IsPathDesign (pathDesignOf S)) :
    IsOpenEmbedding (includeDesign S) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (includeDesign S).continuous (includeDesign_injective S hP)
  intro U hU
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  change IsOpen (closedProjection S ⁻¹' (includeDesign S '' U))
  have he : closedProjection S ⁻¹' (includeDesign S '' U) =
      openRepresentative '' (designProjection S ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨⟨a⟩,ha,hx⟩
      change closedProjection S (openRepresentative a) = closedProjection S x at hx
      have hxR : x ∉ closedRim S :=
        fun h => openRepresentative_not_rim a ((closedProjection_rim_saturated S hP hx).mpr h)
      obtain ⟨b,hb⟩ : x ∈ range (openRepresentative (S := S)) :=
        (openRepresentative_range S).symm ▸ hxR
      refine ⟨b,?_,hb⟩
      change designProjection S b ∈ U
      have hbA : includeDesign S (designProjection S a) =
          includeDesign S (designProjection S b) := by
        rw [includeDesign_reads,includeDesign_reads,hb]
        exact hx
      exact includeDesign_injective S hP hbA ▸ ha
    · rintro ⟨a,ha,rfl⟩
      exact ⟨designProjection S a,ha,rfl⟩
  rw [he]
  exact (openRepresentative_openEmbedding S).isOpenMap _
    (hU.preimage continuous_quot_mk)

end Poincare4D.R10F.R42
