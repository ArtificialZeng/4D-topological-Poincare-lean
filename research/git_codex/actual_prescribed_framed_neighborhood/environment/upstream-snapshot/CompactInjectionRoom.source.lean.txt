import EmbeddedNormalNeighborhoodTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood

/-- Compact pair separation supplies a single injective neighborhood. This
stronger topological version needs continuity and local injection only along
K. No properness or global injection of a local diffeomorphism is assumed. -/
theorem compact_injection_room {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] [T2Space Y] (f : E → Y) (K : Set E) (hK : IsCompact K)
    (hc : ∀ x ∈ K, ContinuousAt f x)
    (hl : ∀ x ∈ K, ∃ U : Set E, U ∈ 𝓝 x ∧ InjOn f U)
    (hi : InjOn f K) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let B : Set (E × E) := {p | f p.1 = f p.2 ∧ p.1 ≠ p.2}
  have hgood : K ×ˢ K ⊆ (closure B)ᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hnear : Bᶜ ∈ 𝓝 (x,y) := by
      by_cases hxy : x = y
      · subst y
        obtain ⟨U,hU,hUi⟩ := hl x hx
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU,
          continuous_snd.continuousAt.preimage_mem_nhds hU] with p hp1 hp2
        exact fun hb => hb.2 (hUi hp1 hp2 hb.1)
      · have hneq : f x ≠ f y := fun h => hxy (hi hx hy h)
        have hcont : ContinuousAt (fun p : E × E => (f p.1,f p.2)) (x,y) :=
          ((hc x hx).comp continuous_fst.continuousAt).prodMk
            ((hc y hy).comp continuous_snd.continuousAt)
        have hopen : IsOpen {p : Y × Y | p.1 ≠ p.2} :=
          (isClosed_eq continuous_fst continuous_snd).isOpen_compl
        filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hneq)] with p hp
        exact fun hb => hp hb.1
    have hp : (x,y) ∈ interior (Bᶜ) := mem_interior_iff_mem_nhds.mpr hnear
    simpa only [interior_compl] using hp
  obtain ⟨U,V,hU,hV,hKU,hKV,hprod⟩ :=
    generalized_tube_lemma hK hK isClosed_closure.isOpen_compl hgood
  refine ⟨U ∩ V,hU.inter hV,(fun _ hx => ⟨hKU hx,hKV hx⟩),?_⟩
  intro x hx y hy hxy
  by_contra hne
  exact (hprod (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩))
    (subset_closure (show (x,y) ∈ B from ⟨hxy,hne⟩))

theorem compactInjectionRoomTarget_holds : compactInjectionRoomTarget := by
  intro E _ _ _ Y _ _ f K O hK hO hKO hc hl hi
  obtain ⟨U,hU,hKU,hUi⟩ := compact_injection_room f K hK
    (fun x hx => hc.continuousAt (hO.mem_nhds (hKO hx)))
    (fun x hx => by
      obtain ⟨V,hV,hxV,_hVO,hVi⟩ := hl x (hKO hx)
      exact ⟨V,hV.mem_nhds hxV,hVi⟩) hi
  exact ⟨U ∩ O,hU.inter hO,(fun _ hx => ⟨hKU hx,hKO hx⟩),inter_subset_right,
    hUi.mono inter_subset_left⟩

end Poincare4D.ActualEmbeddedNormalNeighborhood
