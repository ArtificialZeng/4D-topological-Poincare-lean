import RegularCollarSource

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.RegularCollarAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
variable {X : Type} [TopologicalSpace X] [T2Space X]
variable (g : X→ℝ) (a b : ℝ) (hab : a≤b) (C : ProductCollar g a b hab)

/-- Glue the actual whole product collar by its complete ORIGINAL lower face.
Only established generic closed-adjunction realization is used. -/
theorem exists_collar_attachment (hg : Continuous g) (hc : IsCompact {x | g x≤b}) :
    Nonempty (CollarAttachment g a b hab C) := by
  have hband : IsCompact {x | g x∈Icc a b} :=
    hc.of_isClosed_subset (isClosed_Icc.preimage hg) (fun _ hx => hx.2)
  let : CompactSpace {x : X // g x∈Icc a b} := isCompact_iff_compactSpace.mp hband
  let : CompactSpace (collar g a b) := C.homeo.symm.compactSpace
  let c : collar g a b→X := fun q => (C.homeo q).val
  have hcont : Continuous c := continuous_subtype_val.comp C.homeo.continuous
  have hinj : Injective c := by
    intro q r h
    exact C.homeo.injective (Subtype.ext h)
  have hface (q : level g a) : (attaching g a q).val=c (face g a b hab q) :=
    (C.face_value q).symm
  have hmeet (q : collar g a b) (hq : c q∈{x | g x≤a}) : q∈range (face g a b hab) := by
    have hqa : q.2.val=a := by
      have hv : g (c q)=q.2.val := C.level_value q
      have hp := q.2.property.1
      change g (c q)≤a at hq
      linarith
    refine ⟨q.1,?_⟩
    apply Prod.ext
    · rfl
    · exact Subtype.ext hqa.symm
  have hrange : range c={x | g x∈Icc a b} := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact (C.homeo q).property
    · intro hx
      refine ⟨C.homeo.symm ⟨x,hx⟩,?_⟩
      exact congrArg Subtype.val (C.homeo.apply_symm_apply ⟨x,hx⟩)
  have hunion : ({x | g x≤a}∪range c : Set X)={x | g x≤b} := by
    rw [hrange]
    ext x
    constructor
    · rintro (hx|hx)
      · exact hx.trans hab
      · exact hx.2
    · intro hx
      by_cases ha : g x≤a
      · exact Or.inl ha
      · exact Or.inr ⟨(lt_of_not_ge ha).le,hx⟩
  let E₀ := adjunctionHomeomorphUnionImage (face g a b hab) (attaching g a) c
    hface hinj hcont hmeet (isClosed_le hg continuous_const)
  let E := E₀.trans (Homeomorph.setCongr hunion)
  refine ⟨⟨E,?_,?_⟩⟩
  · intro x
    exact congrArg Subtype.val
      (adjunctionHomeomorphUnionImage_lower (face g a b hab) (attaching g a) c
        hface hinj hcont hmeet (isClosed_le hg continuous_const) x)
  · intro q
    rfl

namespace CollarAttachment
variable {g a b hab C} (E : CollarAttachment g a b hab C)

omit [T2Space X] in
theorem collar_level (q : collar g a b) :
    g (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q)).val=q.2.val := by
  rw [E.collar_value]
  exact C.level_value q

omit [T2Space X] in
theorem inverse_lower (x : SublevelSpace g a) :
    E.homeo.symm ⟨x.val,x.property.trans hab⟩=adjunctionLower (attaching g a) x := by
  apply E.homeo.injective
  rw [Homeomorph.apply_symm_apply]
  exact (Subtype.ext (E.lower_value x)).symm

omit [TopologicalSpace X] [T2Space X] in
/-- The quotient seam is the actual original face point. -/
theorem seam (q : level g a) :
    adjunctionCell (face g a b hab) (attaching g a) (face g a b hab q)=
      adjunctionLower (attaching g a) (attaching g a q) :=
  adjunction_coherence _ _ q

omit [T2Space X] in
/-- Both end traces will use this statement with their ORIGINAL point sets,
not with a trace defined from the new whole-source realization. -/
theorem trace_iff (Q : Set X)
    (hQ : ∀q, (C.homeo q).val∈Q ↔ q.1.val∈Q) (z : source g a b hab) :
    (E.homeo z).val∈Q ↔ z∈sourceTrace g a b hab Q := by
  constructor
  · intro hz
    rcases Quot.exists_rep z with ⟨r,rfl⟩
    cases r with
    | inl q =>
      change (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q)).val∈Q at hz
      rw [E.collar_value] at hz
      exact Or.inr ⟨q,(hQ q).mp hz,rfl⟩
    | inr x =>
      change (E.homeo (adjunctionLower (attaching g a) x)).val∈Q at hz
      rw [E.lower_value] at hz
      exact Or.inl ⟨x,hz,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨q,hq,rfl⟩)
    · rwa [E.lower_value]
    · rw [E.collar_value]
      exact (hQ q).mpr hq

include E in
omit [T2Space X] in
/-- A genuine new source point at the upper face lies outside the whole old
lower-copy image. Thus a nonempty regular band is NOT carrier-preserving. -/
theorem upper_face_outside_lower (hlt : a<b) (q : level g a) :
    adjunctionCell (face g a b hab) (attaching g a) (q,⟨b,hab,le_rfl⟩) ∉
      range (adjunctionLower (i:=face g a b hab) (attaching g a)) := by
  rintro ⟨x,hx⟩
  have hh := congrArg (fun z => g (E.homeo z).val) hx
  rw [E.lower_value,E.collar_level] at hh
  change g x.val=b at hh
  have hxa : g x.val≤a := x.property
  linarith

end CollarAttachment
end Poincare4D.RegularCollarAttachment
