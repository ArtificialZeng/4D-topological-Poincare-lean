import RankTransverseStep

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRankTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition
open ActualRelativePairCover ActualLocalPairTransversality
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual fixed data from the PROVED finite original collision cover,
used with the current intermediate map, without reselecting its chart/bump. -/
theorem step_of_actual_pair_cover
    (d₀ d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (U : Set ℂ) (p : ℂ × ℂ)
    (D : PairCoverData d₀ U p)
    (hchart : MapsTo d D.sourceBuffer (nativeInteriorChart (d₀ p.1)).source)
    (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (L : Set (ℂ × ℂ)) (hL : IsCompact L) (hold : NativePairSurjectiveOn d L)
    (ι : Type) [Finite ι] (C : ι→Set ℂ) (O : ι→Set X)
    (hC : ∀ j,IsCompact (C j)) (hO : ∀ j,IsOpen (O j))
    (hdCO : ∀ j,MapsTo d (C j) (O j))
    (G : Set Ambient) (hG : IsOpen G) (h0G : (0:Ambient)∈G) (ε : ℝ) (hε : 0<ε) :
    ∃ (v : Ambient) (β : ℂ→X), ‖v‖<ε ∧ v∈G ∧
      β=(nativeInteriorChart (d₀ p.1)).patchMap d
        (fun z => nativeInteriorChart (d₀ p.1) (d z)-D.bump z•v) ∧
      ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S,Injective (mfderiv IPlane JFour β z)) ∧
      (∀ j,MapsTo β (C j) (O j)) ∧
      NativePairSurjectiveOn β (L∪D.pairCore) ∧ RelativeReplacement d β U := by
  have hsupp : tsupport D.bump⊆d ⁻¹' (nativeInteriorChart (d₀ p.1)).source :=
    fun _ hz => hchart (D.support_subset_source hz)
  have hpairs : ∀ q∈D.pairBuffer,
      d q.1∈(nativeInteriorChart (d₀ p.1)).source ∧
      d q.2∈(nativeInteriorChart (d₀ p.1)).source := by
    intro q hq
    exact ⟨hchart (D.fst_buffer (subset_closure hq)),hchart (D.snd_buffer (subset_closure hq))⟩
  have hbound : ∀ z,‖D.bump z‖≤1 := by
    intro z
    rw [Real.norm_of_nonneg (D.bump_bounds z).1]
    exact (D.bump_bounds z).2
  obtain ⟨v,β,hv,hvG,hdef,hβ,hβrank,hβconstraints,hβtrans,_hfixed,hβrel,_hcoords⟩ :=
    rankTransverseStepTarget_holds X ι (nativeInteriorChart (d₀ p.1)) d hd
      D.bump D.smooth_bump D.compact_support hsupp hbound U D.support_permitted S hS himm
      L D.pairBuffer hL hold D.open_pairBuffer hpairs D.swapped
      (fun q hq => D.left_one q (subset_closure hq))
      (fun q hq => D.right_zero q (subset_closure hq)) C O hC hO hdCO G hG h0G ε hε
  refine ⟨v,β,hv,hvG,hdef,hβ,hβrank,hβconstraints,?_,hβrel⟩
  intro q hq heq
  apply hβtrans q _ heq
  rcases hq with hq | hq
  · exact Or.inl hq
  · exact Or.inr (D.core_subset_buffer hq)

theorem exact_raw_step_consumer : rankTransverseStepTarget := rankTransverseStepTarget_holds
end Poincare4D.ActualRankTransverseStep
#print axioms Poincare4D.ActualRankTransverseStep.step_of_actual_pair_cover
#print axioms Poincare4D.ActualRankTransverseStep.exact_raw_step_consumer
