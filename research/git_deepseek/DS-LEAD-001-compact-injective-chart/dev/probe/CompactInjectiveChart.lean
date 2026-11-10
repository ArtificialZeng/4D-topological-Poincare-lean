import QuotientChartTarget

/-!
# A chart from a continuous injective map on a compact set (Mathlib-level; the import only supplies Mathlib)

Used for star-like charts induced by cone maps: a continuous injection of a compact space into a Hausdorff space is
a homeomorphism onto its image, so it restricts to an open partial homeomorphism on any open subset of the compact
set whose image is open.
-/

set_option autoImplicit false

namespace Poincare4D.CompactInjectiveChart

open Set

/-- **Target.** -/
theorem exists_chart_of_injOn_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] (f : X → Y) {K U : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K)
    (hU : IsOpen U) (hUK : U ⊆ K) (hfU : IsOpen (f '' U)) :
    ∃ k : OpenPartialHomeomorph X Y, k.source = U ∧ k.target = f '' U ∧ ∀ x ∈ U, k x = f x := by
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let g : ↥K → Y := fun x => f x
  have hg_cont : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  have hg_inj : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hinj x.2 y.2 h)
  have hg_emb : Topology.IsEmbedding g :=
    (hg_cont.isClosedEmbedding hg_inj).toIsEmbedding
  let e : ↥K ≃ₜ Set.range g := hg_emb.toHomeomorph
  let incl : ↥(f '' U) → ↥(Set.range g) := fun y =>
    ⟨y.1, by
      obtain ⟨x, hxU, hx⟩ := y.2
      exact ⟨⟨x, hUK hxU⟩, hx⟩⟩
  have hincl : Continuous incl :=
    Continuous.subtype_mk continuous_subtype_val (fun y => by
      obtain ⟨x, hxU, hx⟩ := y.2
      exact ⟨⟨x, hUK hxU⟩, hx⟩)
  let φ : ↥(f '' U) → X := fun y => ((e.symm (incl y) : ↥K) : X)
  have hφ : Continuous φ := by
    dsimp [φ]
    exact continuous_subtype_val.comp (e.symm.continuous.comp hincl)
  have hfun : (f '' U).domRestrict (Function.invFunOn f K) = φ := by
    funext y
    change Function.invFunOn f K y.1 = ((e.symm (incl y) : ↥K) : X)
    apply hinj
    · obtain ⟨x, hxU, hx⟩ := y.2
      exact Function.invFunOn_mem ⟨x, hUK hxU, hx⟩
    · exact (e.symm (incl y)).2
    · have h1 : f (Function.invFunOn f K y.1) = y.1 := by
        obtain ⟨x, hxU, hx⟩ := y.2
        exact Function.invFunOn_eq ⟨x, hUK hxU, hx⟩
      have h2 : f ((e.symm (incl y) : ↥K) : X) = y.1 := by
        have h := congrArg Subtype.val (e.apply_symm_apply (incl y))
        calc
          f ((e.symm (incl y) : ↥K) : X) = g (e.symm (incl y)) := rfl
          _ = ↑(e (e.symm (incl y))) :=
            (Topology.IsEmbedding.toHomeomorph_apply_coe hg_emb (e.symm (incl y))).symm
          _ = y.1 := h
      rw [h1, h2]
  have hcont : ContinuousOn (Function.invFunOn f K) (f '' U) := by
    rw [continuousOn_iff_continuous_domRestrict, hfun]
    exact hφ
  refine ⟨{ toFun := f
            invFun := Function.invFunOn f K
            source := U
            target := f '' U
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := hU
            open_target := hfU
            continuousOn_toFun := hf.mono hUK
            continuousOn_invFun := hcont }, rfl, rfl, ?_⟩
  · rintro x hx
    exact ⟨x, hx, rfl⟩
  · rintro y ⟨x, hxU, rfl⟩
    rw [hinj.leftInvOn_invFunOn (hUK hxU)]
    exact hxU
  · rintro x hx
    exact hinj.leftInvOn_invFunOn (hUK hx)
  · rintro y ⟨x, hxU, rfl⟩
    exact Function.invFunOn_eq ⟨x, hUK hxU, rfl⟩
  · intro x hx
    rfl

end Poincare4D.CompactInjectiveChart

#print axioms Poincare4D.CompactInjectiveChart.exists_chart_of_injOn_compact
