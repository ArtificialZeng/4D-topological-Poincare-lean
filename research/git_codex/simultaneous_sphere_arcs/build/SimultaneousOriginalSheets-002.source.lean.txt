import EndpointNetworkLemmas

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs ActualWhitneyCircle

/-- A bijective endpoint enumeration of the actual intersection is sufficient:
simultaneous networks are produced on each original sheet, and every common
image point is already one of their prescribed endpoints. -/
theorem original_sheets_of_endpoint_enumeration {Idx V : Type*}
    [Fintype Idx] [TopologicalSpace V]
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (e : Idx ⊕ Idx → V) (he : Injective e)
    (hcover : range e=range f ∩ range g) :
    ∃ A : Idx → CleanArcPair V,
      (∀ i, SphereSheetArcConclusion f g (e (Sum.inl i)) (e (Sum.inr i)) (A i)) ∧
      Pairwise (fun i j => Disjoint (boundaryTrace (A i)) (boundaryTrace (A j))) := by
  classical
  have hends : ∀ z, e z∈range f ∩ range g := by
    intro z
    rw [←hcover]
    exact mem_range_self z
  obtain ⟨α,hαinj,hα0,hα1,hαrange,hαdisj⟩ :=
    original_sheet_network f hf e he (fun z => (hends z).1)
  obtain ⟨β,hβinj,hβ0,hβ1,hβrange,hβdisj⟩ :=
    original_sheet_network g hg e he (fun z => (hends z).2)
  have hαhit : ∀ i t, α i t∈range f ∩ range g → t=0 ∨ t=1 := by
    intro i t ht
    obtain ⟨z,hz⟩ := (show α i t∈range e by rwa [hcover])
    rcases network_hit_endpoint e α hαinj hα0 hα1 hαdisj i t z hz.symm with hh|hh
    · exact Or.inl hh.2
    · exact Or.inr hh.2
  have hβhit : ∀ i t, β i t∈range f ∩ range g → t=0 ∨ t=1 := by
    intro i t ht
    obtain ⟨z,hz⟩ := (show β i t∈range e by rwa [hcover])
    rcases network_hit_endpoint e β hβinj hβ0 hβ1 hβdisj i t z hz.symm with hh|hh
    · exact Or.inl hh.2
    · exact Or.inr hh.2
  have hcross : ∀ i j s t, α i s=β j t →
      i=j ∧ ((s=0 ∧ t=0) ∨ (s=1 ∧ t=1)) := by
    intro i j s t hst
    have hi : α i s∈range f ∩ range g :=
      ⟨hαrange i s,hst.symm ▸ hβrange j t⟩
    obtain ⟨z,hz⟩ := (show α i s∈range e by rwa [hcover])
    have ha := network_hit_endpoint e α hαinj hα0 hα1 hαdisj i s z hz.symm
    have hb := network_hit_endpoint e β hβinj hβ0 hβ1 hβdisj j t z
      (hst.symm.trans hz.symm)
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact ⟨Sum.inl.inj (ha.1.symm.trans hb.1),Or.inl ⟨ha.2,hb.2⟩⟩
    · have hh : (Sum.inl i : Idx ⊕ Idx)=Sum.inr j := ha.1.symm.trans hb.1
      cases hh
    · have hh : (Sum.inr i : Idx ⊕ Idx)=Sum.inl j := ha.1.symm.trans hb.1
      cases hh
    · exact ⟨Sum.inr.inj (ha.1.symm.trans hb.1),Or.inr ⟨ha.2,hb.2⟩⟩
  let A : Idx → CleanArcPair V := fun i =>
    ⟨α i,β i,hαinj i,hβinj i,(hα0 i).trans (hβ0 i).symm,
      (hα1 i).trans (hβ1 i).symm,fun s t hst => (hcross i i s t hst).2⟩
  refine ⟨A,?_,?_⟩
  · intro i
    refine ⟨hα0 i,hα1 i,hβ0 i,hβ1 i,hαrange i,hβrange i,?_,?_⟩
    · intro t ht0 ht1 hi
      exact (hαhit i t hi).elim ht0 ht1
    · intro t ht0 ht1 hi
      exact (hβhit i t hi).elim ht0 ht1
  · intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    rcases hzi with hzi|hzi <;> rcases hzj with hzj|hzj
    · exact (disjoint_left.mp (hαdisj hij)) hzi hzj
    · obtain ⟨s,hs⟩ := hzi
      obtain ⟨t,ht⟩ := hzj
      exact hij (hcross i j s t (hs.trans ht.symm)).1
    · obtain ⟨s,hs⟩ := hzi
      obtain ⟨t,ht⟩ := hzj
      exact hij (hcross j i t s (ht.trans hs.symm)).1.symm
    · exact (disjoint_left.mp (hβdisj hij)) hzi hzj

end Poincare4D.SimultaneousSphereArcs

#print axioms Poincare4D.SimultaneousSphereArcs.original_sheets_of_endpoint_enumeration
