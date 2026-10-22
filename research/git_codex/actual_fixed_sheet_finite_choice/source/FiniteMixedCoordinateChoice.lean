import ProcessedMixedRegion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteChoice
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover FiniteNativePatchFamily

/-- Actual mixed Sard selection in the original ordered family. The tail is
zero until its coordinate is selected. The fixed right sheet never moves. -/
theorem finite_mixed_coordinate_choice : fixedSheetFiniteChoiceTarget := by
  intro X _ _ _ _ n d g hg S U hS center data η hη R hR hinit
  dsimp only
  intro hsmooth hrank hchart
  classical
  let e := fun i => (data i).chart
  let ρ := fun i => (data i).bump
  let A := fun i => (data i).pairCore
  let B := fun i => (data i).sourceBuffer
  let f := masterFamily e ρ d
  have hzero : f 0=d := ordered_zero e ρ d (List.finRange n)
  have H : ∀ k : ℕ, k≤n → ∃ v : Parameters n, ‖v‖<η ∧
      (∀ j, k≤j.val → v j=0) ∧
      NativeMixedSurjectiveOn (f v) g (processedMixedRegion R A k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0,by simpa only [norm_zero] using hη,fun _ _=>rfl,?_⟩
      rw [hzero,processedMixedRegion_zero]
      exact hinit
    | succ k ih =>
      intro hk
      obtain ⟨v,hv,htail,htrans⟩ := ih (by omega)
      let i : Fin n := ⟨k,by omega⟩
      have hik : i.val=k := rfl
      have hcur : f v=prefixFamily e ρ d i.val v :=
        master_eq_prefix_of_tail_zero e ρ d i.val v htail
      have hcurB : ∀ j, MapsTo (f v) (B j) (e j).source := hchart v hv
      have hsupp : tsupport (ρ i)⊆(f v) ⁻¹' (e i).source :=
        fun z hz => hcurB i ((data i).support_subset_source hz)
      have hbound (z : ℂ) : ‖ρ i z‖≤1 := by
        rw [Real.norm_of_nonneg ((data i).bump_bounds z).1]
        exact ((data i).bump_bounds z).2
      have hpairs : ∀ q∈(data i).pairBuffer,
          f v q.1∈(e i).source ∧ g q.2∈(e i).source := by
        intro q hq
        exact ⟨hcurB i ((data i).fst_buffer (subset_closure hq)),
          (data i).snd_chart_safe q (subset_closure hq)⟩
      let G : Set Ambient := {w | Function.update v i w∈ball 0 η}
      have hu : Continuous (fun w : Ambient => Function.update v i w) := by
        apply continuous_pi
        intro j
        by_cases hji : j=i
        · subst j
          have he : (fun w : Ambient => Function.update v i w i)=(fun w : Ambient=>w) := by
            funext w
            exact Function.update_self i w v
          rw [he]
          exact continuous_id
        · simpa only [Function.update_of_ne hji] using (continuous_const : Continuous (fun _ : Ambient=>v j))
      have hGo : IsOpen G := isOpen_ball.preimage hu
      have h0G : (0 : Ambient)∈G := by
        have hu0 : Function.update v i 0=v := Function.update_eq_self_iff.mpr (htail i (by rfl)).symm
        change Function.update v i 0∈ball 0 η
        rw [hu0]
        simpa only [mem_ball,dist_zero_right] using hv
      have hempty : ActualLocalPairTransversality.NativePairSurjectiveOn
          (f v) (∅ : Set (ℂ × ℂ)) := by
        intro q hq
        exact (notMem_empty q hq).elim
      obtain ⟨w,β,_hw,hwG,hdef,_hβ,_hβrank,_hβself,hβtrans,
          _hβchart,_hβfixed,_hβrel,_hβcoords⟩ :=
        fixedSheetRankStepTarget_holds X (Fin n) (e i) (data i).pairChart
          (f v) g (hsmooth v hv) hg
          (ρ i) (data i).smooth_bump (data i).compact_support hsupp hbound
          U (data i).support_permitted S hS (hrank v hv)
          ∅ isCompact_empty hempty
          (processedMixedRegion R A k) (data i).pairBuffer
          (processedMixedRegion_compact R hR A (fun j=>(data j).compact_pairCore) k)
          htrans (data i).open_pairBuffer hpairs
          (fun q hq=>(data i).left_one q (subset_closure hq))
          B (fun j=>(e j).source) (fun j=>(data j).compact_sourceBuffer)
          (fun j=>(e j).open_source) hcurB G hGo h0G 1 (by norm_num)
      have hnew : f (Function.update v i w)=β := by
        change masterFamily e ρ d (Function.update v i w)=β
        rw [master_after_coordinate_update e ρ d i v w (fun j hj=>htail j (by omega)),←hcur]
        exact hdef.symm
      refine ⟨Function.update v i w,?_,?_,?_⟩
      · simpa only [G,mem_ofPred_eq,mem_ball,dist_zero_right] using hwG
      · intro j hj
        have hji : j≠i := by intro h; subst j; change k+1≤k at hj; omega
        rw [Function.update_of_ne hji]
        exact htail j (by omega)
      · rw [hnew]
        intro q hq heq
        exact hβtrans q
          (processedMixedRegion_next_subset R A i (data i).pairBuffer
            (data i).pairChart.source (data i).core_subset_buffer
            (data i).pair_chart_safe hq) heq
  obtain ⟨v,hv,_htail,htrans⟩ := H n le_rfl
  exact ⟨v,hv,by simpa only [processedMixedRegion_length] using htrans⟩
end Poincare4D.ActualFixedSheetFiniteChoice
