import TripleMasterAlgebra
import TripleResidualStability
import FixedTriplePatchStep
import FiniteTransverseChoice

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualLocalTripleExclusion ActualTriplePatchStep
open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual finite two-coordinate chooser. The SAME fixed master family
is used at every stage. Its arbitrary open gate retains all global native
conditions, while the local Sard step preserves prior compact triple cores.
No centre is required to remain a triple after an earlier perturbation. -/
theorem exists_finite_triple_free_master_parameter {n : ℕ}
    (d : ℂ → X) (U : Set ℂ) (center : Fin n → Triple)
    (D : ∀ i, TripleCoverData d U (center i))
    (η : ℝ) (hη : 0<η) (R : Set Triple) (hR : IsCompact R)
    (hinit : TripleFreeOn d R)
    (hsmooth : ∀ v : Parameters (n*2), ‖v‖<η →
      ContMDiff IPlane JFour ∞ (masterFamily (packetCharts D) (packetBumps D) d v))
    (hchart : ∀ v : Parameters (n*2), ‖v‖<η → ∀ i,
      MapsTo (masterFamily (packetCharts D) (packetBumps D) d v)
        (D i).sourceBuffer (D i).chart.source) :
    ∃ v : Parameters (n*2), ‖v‖<η ∧
      TripleFreeOn (masterFamily (packetCharts D) (packetBumps D) d v)
        (processedTripleRegion R (fun i=>(D i).core) n) := by
  classical
  let e := packetCharts D
  let ρ := packetBumps D
  let A := fun i => (D i).core
  let f := masterFamily e ρ d
  have hzero : f 0=d := ordered_zero e ρ d (List.finRange (n*2))
  have H : ∀ k : ℕ, k≤n → ∃ v : Parameters (n*2), ‖v‖<η ∧
      (∀ j,2*k ≤ j.val → v j=0) ∧ TripleFreeOn (f v) (processedTripleRegion R A k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0,by simpa only [norm_zero] using hη,fun _ _=>rfl,?_⟩
      rw [hzero,processedTripleRegion_zero]
      exact hinit
    | succ k ih =>
      intro hk
      obtain ⟨v,hv,htail,hfree⟩ := ih (by omega)
      let i : Fin n := ⟨k,by omega⟩
      have hik : i.val=k := rfl
      have htaili : ∀ j,2*i.val ≤ j.val → v j=0 := htail
      have hcur : f v=prefixFamily e ρ d (2*i.val) v :=
        master_eq_prefix_of_tail_zero e ρ d (2*i.val) v htaili
      have hcurB : ∀ j,MapsTo (f v) (D j).sourceBuffer (D j).chart.source := hchart v hv
      have hρs : tsupport (D i).leftBump ⊆ (f v) ⁻¹' (D i).chart.source :=
        fun z hz=>hcurB i ((D i).support_left_buffer hz)
      have hηs : tsupport (D i).rightBump ⊆ (f v) ⁻¹' (D i).chart.source :=
        fun z hz=>hcurB i ((D i).support_right_buffer hz)
      have htriplechart : ∀ q∈(D i).buffer,
          f v q.1∈(D i).chart.source ∧ f v q.2.1∈(D i).chart.source ∧
          f v q.2.2∈(D i).chart.source := by
        intro q hq
        exact ⟨hcurB i ((D i).first_buffer hq),
          hcurB i ((D i).second_buffer hq),hcurB i ((D i).third_buffer hq)⟩
      let L := (D i).order.homeomorph '' processedTripleRegion R A k
      have hL : IsCompact L :=
        (processedTripleRegion_compact R hR A (fun j=>(D j).compact_core) k).image
          (D i).order.homeomorph.continuous
      have hLfree : NoTriplesOn (f v) L :=
        (tripleFreeOn_order_image_iff (f v) (D i).order _).mpr hfree
      let G : Set TripleParameters := {p | updateTwo v i p∈ball 0 η}
      have hu : Continuous (fun p : TripleParameters => updateTwo v i p) := by
        apply continuous_pi
        intro j
        by_cases hjr : j=rightIndex i
        · subst j
          simpa only [updateTwo,Function.update_self] using
            (continuous_apply (1 : Fin 2))
        · by_cases hjl : j=leftIndex i
          · subst j
            simpa only [updateTwo,Function.update_of_ne hjr,Function.update_self] using
              (continuous_apply (0 : Fin 2))
          · simpa only [updateTwo,Function.update_of_ne hjr,Function.update_of_ne hjl] using
              (continuous_const : Continuous (fun _ : TripleParameters=>v j))
      have hGo : IsOpen G := isOpen_ball.preimage hu
      have h0G : (0 : TripleParameters)∈G := by
        change updateTwo v i 0∈ball 0 η
        rw [updateTwo_zero v i htaili]
        simpa only [mem_ball,dist_zero_right] using hv
      obtain ⟨p,β,_hp,hpG,hdef,_hβ,_hrel,hβfree⟩ :=
        fixedTriplePatchStepTarget_holds X (D i).chart (f v) (hsmooth v hv)
          (D i).leftBump (D i).rightBump (D i).smooth_left (D i).smooth_right
          (D i).compact_left (D i).compact_right (D i).bounds (D i).disjoint
          hρs hηs U (D i).support_left_permitted (D i).support_right_permitted
          (D i).buffer (D i).open_buffer htriplechart (D i).plateau
          L hL hLfree G hGo h0G 1 (by norm_num)
      have hnew : f (updateTwo v i p)=β := by
        change masterFamily (packetCharts D) (packetBumps D) d (updateTwo v i p)=β
        rw [master_after_two_updates D v i p htaili,←hcur]
        exact hdef.symm
      refine ⟨updateTwo v i p,?_,updateTwo_tail_zero v i p htaili,?_⟩
      · simpa only [G,mem_ofPred_eq,mem_ball,dist_zero_right] using hpG
      · rw [hnew]
        intro q hq heq
        have hmem : (D i).order.homeomorph q∈L ∪ (D i).buffer := by
          rcases processedTripleRegion_next_subset R A i hq with hq|hq
          · exact Or.inl ⟨q,hq,rfl⟩
          · exact Or.inr ((D i).core_buffer hq)
        exact hβfree _ hmem ((same_image_order_iff β (D i).order q).mpr heq)
  obtain ⟨v,hv,_htail,hfree⟩ := H n le_rfl
  exact ⟨v,hv,hfree⟩

end Poincare4D.ActualFiniteTripleExclusion
