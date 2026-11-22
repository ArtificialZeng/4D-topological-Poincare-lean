import I5XRetractPi1

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem glue_trace_set_retract {A T D : Set (W U)} (hA : IsClosed A) (hT : IsClosed T)
    (hAT : A ⊆ T) (h : StratRetract U (T \ interior A) (frontier A ∪ D)) :
    I5X.SetRetract T (A ∪ D) := by
  classical
  obtain ⟨hSub,H,hZero,hStay,hOne,hFix,_,_⟩ := h
  have hK : A ∪ D ⊆ T := union_subset hAT (subset_union_right.trans (hSub.trans sdiff_subset))
  let f (p : unitInterval × T) : W U :=
    if hx : p.2.val ∈ A then p.2.val else H (p.1,⟨p.2.val,p.2.property,
      fun hi => hx (interior_subset hi)⟩)
  let L : Set (unitInterval × T) := (fun p => p.2.val) ⁻¹' A
  let R : Set (unitInterval × T) := (fun p => p.2.val) ⁻¹' (T \ interior A)
  have hfL (p : unitInterval × T) (hp : p ∈ L) : f p = p.2.val := dite_eq_left hp
  have hfR (p : unitInterval × T) (hp : p ∈ R) : f p = H (p.1,⟨p.2.val,hp⟩) := by
    dsimp [f]
    split_ifs with hx
    · exact (hFix p.1 ⟨p.2.val,hp⟩ (Or.inl ⟨subset_closure hx,hp.2⟩)).symm
    · rfl
  have hL : IsClosed L := hA.preimage (continuous_subtype_val.comp continuous_snd)
  have hR : IsClosed R := (hT.inter isOpen_interior.isClosed_compl).preimage
    (continuous_subtype_val.comp continuous_snd)
  have hCover : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p.2.val ∈ A
    · exact Or.inl hp
    · exact Or.inr ⟨p.2.property,fun hi => hp (interior_subset hi)⟩
  have hcL : ContinuousOn f L :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr hfL
  have hcR : ContinuousOn f R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : R => H (p.val.1,⟨p.val.2.val,p.property⟩)) :=
      H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    exact hc.congr (fun p => (hfR p.val p.property).symm)
  have hc : Continuous f := by
    have hh := hcL.union_of_isClosed hcR hL hR
    rwa [hCover,continuousOn_univ] at hh
  have hIn (p : unitInterval × T) : f p ∈ T := by
    by_cases hx : p.2.val ∈ A
    · exact hfL p hx ▸ p.2.property
    · have hp : p ∈ R := ⟨p.2.property,fun hi => hx (interior_subset hi)⟩
      rw [hfR p hp]
      exact (hStay _ _).1
  refine ⟨hK,⟨fun p => ⟨f p,hIn p⟩,hc.subtype_mk _⟩,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    change f (0,x) = x.val
    by_cases hx : x.val ∈ A
    · exact hfL (0,x) hx
    · exact (hfR (0,x) ⟨x.property,fun hi => hx (interior_subset hi)⟩).trans (hZero _)
  · intro x
    change f (1,x) ∈ A ∪ D
    by_cases hx : x.val ∈ A
    · exact hfL (1,x) hx ▸ Or.inl hx
    · rw [hfR (1,x) ⟨x.property,fun hi => hx (interior_subset hi)⟩]
      exact (union_subset_union_left _ hA.frontier_subset) (hOne _)
  · intro t x hx
    apply Subtype.ext
    change f (t,x) = x.val
    by_cases hxA : x.val ∈ A
    · exact hfL (t,x) hxA
    · rw [hfR (t,x) ⟨x.property,fun hi => hxA (interior_subset hi)⟩]
      exact hFix _ _ (Or.inr (hx.resolve_left hxA))

end Poincare4D.H1.Handle.I3U
