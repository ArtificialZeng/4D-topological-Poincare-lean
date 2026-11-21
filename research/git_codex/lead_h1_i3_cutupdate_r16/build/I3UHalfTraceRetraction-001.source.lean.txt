import I3CExchangeMoves

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The endpoint of the trace retraction extends over the smaller closed tail
and fixes the whole adjoined core. It preserves both physical sides. -/
theorem stratified_core_retraction {A T D : Set (W U)} (hA : IsClosed A) (hT : IsClosed T)
    (h : StratRetract U (T \ interior A) (frontier A ∪ D)) :
    ∃ F : C(T, (A ∪ D : Set (W U))),
      (∀ x : T, x.val ∈ A ∪ D → (F x).val = x.val) ∧
      ∀ s (x : T), x.val ∈ sideSet U s → (F x).val ∈ sideSet U s := by
  classical
  obtain ⟨_,H,_,_,hOne,hFix,hBot,hTop⟩ := h
  let f (p : T) : W U := if hx : p.val ∈ A then p.val else
    H (1,⟨p.val,p.property,fun hi => hx (interior_subset hi)⟩)
  let L : Set T := Subtype.val ⁻¹' A
  let R : Set T := Subtype.val ⁻¹' (T \ interior A)
  have hfL (p : T) (hp : p ∈ L) : f p = p.val := dite_eq_left hp
  have hfR (p : T) (hp : p ∈ R) : f p = H (1,⟨p.val,hp⟩) := by
    dsimp [f]
    split_ifs with hx
    · exact (hFix 1 ⟨p.val,hp⟩ (Or.inl ⟨subset_closure hx,hp.2⟩)).symm
    · rfl
  have hL : IsClosed L := hA.preimage continuous_subtype_val
  have hR : IsClosed R := (hT.inter isOpen_interior.isClosed_compl).preimage continuous_subtype_val
  have hCover : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p.val ∈ A
    · exact Or.inl hp
    · exact Or.inr ⟨p.property,fun hi => hp (interior_subset hi)⟩
  have hcL : ContinuousOn f L := continuous_subtype_val.continuousOn.congr hfL
  have hcR : ContinuousOn f R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : R => H (1,⟨p.val.val,p.property⟩)) :=
      H.continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    exact hc.congr (fun p => (hfR p.val p.property).symm)
  have hc : Continuous f := by
    have hh := hcL.union_of_isClosed hcR hL hR
    rwa [hCover,continuousOn_univ] at hh
  have hIn (p : T) : f p ∈ A ∪ D := by
    by_cases hx : p.val ∈ A
    · exact hfL p hx ▸ Or.inl hx
    · rw [hfR p ⟨p.property,fun hi => hx (interior_subset hi)⟩]
      exact (union_subset_union_left _ hA.frontier_subset) (hOne _)
  refine ⟨⟨fun p => ⟨f p,hIn p⟩,hc.subtype_mk _⟩,?_,?_⟩
  · intro x hx
    by_cases hxA : x.val ∈ A
    · exact hfL x hxA
    · have ht : x ∈ R := ⟨x.property,fun hi => hxA (interior_subset hi)⟩
      exact (hfR x ht).trans (hFix 1 ⟨x.val,ht⟩ (Or.inr (hx.resolve_left hxA)))
  · intro s x hx
    change f x ∈ sideSet U s
    by_cases hxA : x.val ∈ A
    · exact hfL x hxA ▸ hx
    · have ht : x ∈ R := ⟨x.property,fun hi => hxA (interior_subset hi)⟩
      rw [hfR x ht]
      cases s
      · exact hBot 1 ⟨x.val,ht⟩ hx
      · exact hTop 1 ⟨x.val,ht⟩ hx

theorem half_attach_retracts_to_core_union {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .attach) :
    ∃ F : C(r.tail, (X ∪ M.site.disk : Set (W U))),
      (∀ x : r.tail, x.val ∈ X ∪ M.site.disk → (F x).val = x.val) ∧
      ∀ s (x : r.tail), x.val ∈ sideSet U s → (F x).val ∈ sideSet U s := by
  apply stratified_core_retraction (neat_isClosed N) r.closed
  have h := r.retract_core
  simpa only [trace,hm,iUnion_const] using h

end Poincare4D.H1.Handle.I3U
