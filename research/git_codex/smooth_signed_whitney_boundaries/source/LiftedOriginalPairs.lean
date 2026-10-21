import LiftedSheetNetwork

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
universe u v w z
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {V : Type w} [TopologicalSpace V] [ChartedSpace H V]

/-- The selected smooth extensions are retained while proving cleanliness
and disjointness on the actual ORIGINAL sheets. -/
theorem lifted_sheets_of_endpoint_enumeration {Idx : Type z} [Fintype Idx]
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (hfs : ContMDiff (𝓡 2) J ∞ f) (hgs : ContMDiff (𝓡 2) J ∞ g)
    (hfr : ∀ x, Injective (mfderiv (𝓡 2) J f x))
    (hgr : ∀ x, Injective (mfderiv (𝓡 2) J g x))
    (e : Idx ⊕ Idx → V) (he : Injective e)
    (hcover : range e=range f ∩ range g) :
    ∃ A : Idx → LiftedSmoothPair J f g,
      (∀ i, SphereSheetArcConclusion f g (e (Sum.inl i)) (e (Sum.inr i)) (A i).smooth.pair) ∧
      Pairwise (fun i j => Disjoint
        (SimultaneousSphereArcs.boundaryTrace (A i).smooth.pair)
        (SimultaneousSphereArcs.boundaryTrace (A j).smooth.pair)) := by
  classical
  have hends : ∀ z, e z∈range f ∩ range g := by
    intro z
    rw [←hcover]
    exact mem_range_self z
  obtain ⟨L⟩ := exists_lifted_sheet_network f hf hfs hfr e he (fun z => (hends z).1)
  obtain ⟨R⟩ := exists_lifted_sheet_network g hg hgs hgr e he (fun z => (hends z).2)
  let N := L.network
  let M := R.network
  let α := N.arc
  let β := M.arc
  have hαinj := N.arc_injective
  have hβinj := M.arc_injective
  have hα0 := N.arc_zero
  have hα1 := N.arc_one
  have hβ0 := M.arc_zero
  have hβ1 := M.arc_one
  have hαrange := N.arc_in_sheet
  have hβrange := M.arc_in_sheet
  have hαdisj := N.arc_disjoint
  have hβdisj := M.arc_disjoint
  have hαhit : ∀ i t, α i t∈range f ∩ range g → t=0 ∨ t=1 := by
    intro i t ht
    obtain ⟨z,hz⟩ := (show α i t∈range e by rwa [hcover])
    rcases SimultaneousSphereArcs.network_hit_endpoint e α hαinj hα0 hα1 hαdisj i t z hz.symm with hh|hh
    · exact Or.inl hh.2
    · exact Or.inr hh.2
  have hβhit : ∀ i t, β i t∈range f ∩ range g → t=0 ∨ t=1 := by
    intro i t ht
    obtain ⟨z,hz⟩ := (show β i t∈range e by rwa [hcover])
    rcases SimultaneousSphereArcs.network_hit_endpoint e β hβinj hβ0 hβ1 hβdisj i t z hz.symm with hh|hh
    · exact Or.inl hh.2
    · exact Or.inr hh.2
  have hcross : ∀ i j s t, α i s=β j t →
      i=j ∧ ((s=0 ∧ t=0) ∨ (s=1 ∧ t=1)) := by
    intro i j s t hst
    have hi : α i s∈range f ∩ range g :=
      ⟨hαrange i s,hst.symm ▸ hβrange j t⟩
    obtain ⟨z,hz⟩ := (show α i s∈range e by rwa [hcover])
    have ha := SimultaneousSphereArcs.network_hit_endpoint e α hαinj hα0 hα1 hαdisj i s z hz.symm
    have hb := SimultaneousSphereArcs.network_hit_endpoint e β hβinj hβ0 hβ1 hβdisj j t z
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
  let B : Idx → LiftedSmoothPair J f g := fun i =>
    { smooth :=
        { pair := A i
          leftExtension := N.extension i
          rightExtension := M.extension i
          left_smooth := N.smooth i
          right_smooth := M.smooth i
          left_regular := fun t _ => N.regular i t
          right_regular := fun t _ => M.regular i t
          left_agrees := fun _ => rfl
          right_agrees := fun _ => rfl }
      leftSource := L.source i
      rightSource := R.source i
      left_source_smooth := L.source_smooth i
      right_source_smooth := R.source_smooth i
      left_factor := L.factor i
      right_factor := R.factor i }
  refine ⟨B,?_,?_⟩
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

end Poincare4D.SmoothSignedWhitneyBoundaries

#print axioms Poincare4D.SmoothSignedWhitneyBoundaries.lifted_sheets_of_endpoint_enumeration
