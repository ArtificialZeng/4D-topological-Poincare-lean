import MixedTripleChoiceAlgebra
import MixedTripleProcessed

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteChoice
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualLocalTripleExclusion ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open ActualMixedTripleFiniteCover ActualFiniteTripleExclusion FiniteNativePatchFamily
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Actual finite selection in the SAME 2n-coordinate family. At each stage
only the next two zero coordinates change, and the fixed sphere g is retained. -/
theorem mixedTripleFiniteChoiceTarget_holds : mixedTripleFiniteChoiceTarget := by
  intro X _ _ _ _ n d g hg U center D η hη R hR hinit hsmooth hchart
  let e := mixedPacketCharts D
  let ρ := mixedPacketBumps D
  let A := fun i => (D i).core
  let f := masterFamily e ρ d
  have hzero : f 0=d := ordered_zero e ρ d (List.finRange (n*2))
  have H : ∀ k : ℕ, k≤n → ∃ v : Parameters (n*2), ‖v‖<η ∧
      (∀ j,2*k≤j.val → v j=0) ∧
      NoMixedTriplesOn (f v) g (processedMixedRegion R A k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0,by simpa only [norm_zero] using hη,fun _ _=>rfl,?_⟩
      rw [hzero,processedMixedRegion_zero]
      exact hinit
    | succ k ih =>
      intro hk
      obtain ⟨v,hv,htail,hfree⟩ := ih (by omega)
      let i : Fin n := ⟨k,by omega⟩
      have htaili : ∀ j,2*i.val≤j.val → v j=0 := htail
      have hcur : f v=prefixFamily e ρ d (2*i.val) v :=
        master_eq_prefix_of_tail_zero e ρ d (2*i.val) v htaili
      have hcurB : ∀ j, MapsTo (f v) (D j).sourceBuffer (D j).chart.source := hchart v hv
      have hρs : tsupport (D i).leftBump⊆(f v) ⁻¹' (D i).chart.source :=
        fun z hz=>hcurB i ((D i).support_left_buffer hz)
      have hηs : tsupport (D i).rightBump⊆(f v) ⁻¹' (D i).chart.source :=
        fun z hz=>hcurB i ((D i).support_right_buffer hz)
      have htriplechart : ∀ q∈(D i).buffer,
          f v q.1∈(D i).chart.source ∧ f v q.2.1∈(D i).chart.source ∧
          g q.2.2∈(D i).chart.source := by
        intro q hq
        exact ⟨hcurB i ((D i).first_buffer hq),
          hcurB i ((D i).second_buffer hq),(D i).fixed_sphere_safe q hq⟩
      let L := processedMixedRegion R A k
      have hL : IsCompact L :=
        processedMixedRegion_compact R hR A (fun j=>(D j).compact_core) k
      let G : Set TripleParameters := {p | updateTwo v i p∈ball 0 η}
      have hu : Continuous (fun p : TripleParameters=>updateTwo v i p) := by
        apply continuous_pi
        intro j
        by_cases hjr : j=rightIndex i
        · subst j
          simpa only [updateTwo,Function.update_self] using
            (continuous_apply (1:Fin 2))
        · by_cases hjl : j=leftIndex i
          · subst j
            simpa only [updateTwo,Function.update_of_ne hjr,Function.update_self] using
              (continuous_apply (0:Fin 2))
          · simpa only [updateTwo,Function.update_of_ne hjr,Function.update_of_ne hjl] using
              (continuous_const : Continuous (fun _ : TripleParameters=>v j))
      have hGo : IsOpen G := isOpen_ball.preimage hu
      have h0G : (0:TripleParameters)∈G := by
        change updateTwo v i 0∈ball 0 η
        rw [updateTwo_zero v i htaili]
        simpa only [mem_ball,dist_zero_right] using hv
      obtain ⟨p,β,_hp,hpG,hdef,_hβ,_hrel,hβfree⟩ :=
        fixedMixedTriplePatchTarget_holds X (D i).chart (D i).pairChart
          (f v) g (hsmooth v hv) hg
          (D i).leftBump (D i).rightBump (D i).smooth_left (D i).smooth_right
          (D i).compact_left (D i).compact_right (D i).bounds (D i).disjoint
          hρs hηs U (D i).support_left_permitted (D i).support_right_permitted
          (D i).buffer (D i).open_buffer htriplechart (D i).plateau
          L hL hfree G hGo h0G 1 (by norm_num)
      have hnew : f (updateTwo v i p)=β := by
        change masterFamily (mixedPacketCharts D) (mixedPacketBumps D) d
          (updateTwo v i p)=β
        rw [mixed_master_after_two_updates D v i p htaili,←hcur]
        exact hdef.symm
      refine ⟨updateTwo v i p,?_,updateTwo_tail_zero v i p htaili,?_⟩
      · simpa only [G,mem_ofPred_eq,mem_ball,dist_zero_right] using hpG
      · rw [hnew]
        intro q hq heq
        apply hβfree q _ heq
        rcases processedMixedRegion_next_subset R A i hq with hq | hq
        · exact Or.inl hq
        · exact Or.inr ⟨(D i).core_buffer hq,(D i).core_chart hq⟩
  obtain ⟨v,hv,_htail,hfree⟩ := H n le_rfl
  refine ⟨v,hv,?_⟩
  change NoMixedTriplesOn (f v) g (R ∪ ⋃ i,A i)
  rw [←processedMixedRegion_full R A]
  exact hfree

#print axioms mixedTripleFiniteChoiceTarget_holds
end Poincare4D.ActualMixedTripleFiniteChoice
