import R11FReturnedInterior
import R11FNativeSeam

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing
open ManifoldRelativeImmersion (JFour)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : ThreadingRequestR3 R S₀ S₁ Q}

/-- Transport the actual chosen open handle by the actual covering H4 tube.
This keeps the whole open normal radius, including points outside the smaller
compact normal product used by the move. -/
def transportedH4OpenProduct (c : ReturnedChartR3 ρ) (cover : Covered c) :
    C(ThreadingContract.OpenHandle Q,S₁) :=
  ⟨fun z => (c.tube.terminal ⟨c.chosen.openChart z,cover (c.chosen.in_tower (mem_range_self z))⟩).val,
    continuous_subtype_val.comp (c.tube.terminal.continuous.comp
      (c.chosen.openChart.continuous.subtype_mk _))⟩

theorem transportedH4OpenProduct_embedding (c : ReturnedChartR3 ρ) (cover : Covered c) :
    IsEmbedding (transportedH4OpenProduct c cover) := by
  have h : IsEmbedding (fun z : ThreadingContract.OpenHandle Q =>
      (⟨c.chosen.openChart z,cover (c.chosen.in_tower (mem_range_self z))⟩ : c.tube.source)) :=
    c.chosen.open_embedding.codRestrict _ (fun z => cover (c.chosen.in_tower (mem_range_self z)))
  exact IsEmbedding.subtypeVal.comp (c.tube.terminal.isEmbedding.comp h)

theorem transportedH4OpenProduct_ret (c : ReturnedChartR3 ρ) (cover : Covered c)
    (z : ThreadingContract.CompactHandle Q ρ.radius) :
    transportedH4OpenProduct c cover (ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 z)
      = c.returned.chart z := by
  rw [c.returned.transport_eq z]
  change (c.tube.terminal ⟨_,_⟩).val = (c.tube.terminal ⟨_,_⟩).val
  congr 1
  apply congrArg c.tube.terminal
  exact Subtype.ext (c.chosen.restrict_eq z).symm

/-- H4 transports the chosen open handle into the same four-level. A
compact product agreeing with this returned marking does not assert a
sheet-adapted extension across the shadow. -/
theorem transportedH4OpenProduct_open_radial [ChartedSpace (EuclideanHalfSpace 4) S₁]
    (c : ReturnedChartR3 ρ) (cover : Covered c) :
    ∃ f : C(returnedInteriorDomain Q normalRadius,S₁), IsOpenEmbedding f ∧
      ∀ z : ThreadingContract.CompactHandle Q ρ.radius, ‖z.1.val‖ < rootR Q →
        ∃ w : returnedInteriorDomain Q normalRadius, w.val = (z.1.val,z.2.val) ∧
          f w = c.returned.chart z := by
  let enter : returnedInteriorDomain Q normalRadius → ThreadingContract.OpenHandle Q :=
    fun z => (⟨z.val.1,ball_subset_closedBall z.property.1⟩,⟨z.val.2,z.property.2⟩)
  have henter : Continuous enter :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let f : C(returnedInteriorDomain Q normalRadius,S₁) :=
    ⟨transportedH4OpenProduct c cover ∘ enter,(transportedH4OpenProduct c cover).continuous.comp henter⟩
  have hsub : IsEmbedding enter := by
    apply IsEmbedding.of_comp (g := fun v : ThreadingContract.OpenHandle Q => (v.1.val,v.2.val)) henter
    · exact continuous_subtype_val.prodMap continuous_subtype_val
    · exact IsEmbedding.subtypeVal
  have hEmb := (transportedH4OpenProduct_embedding c cover).comp hsub
  have h₂opens : IsOpenMap f :=
    isOpenMap_of_chart_injection 𝓘(ℝ,ℂ × ℂ) JFour
      (by simp [Module.finrank_prod]) (fun _ => BoundarylessManifold.isInteriorPoint)
      f.continuous hEmb.injective
  refine ⟨f,⟨hEmb,h₂opens.isOpen_range⟩,?_⟩
  intro z hr
  have hz : z.2.val ∈ ball (0 : ℂ) normalRadius :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.2.property).trans_lt ρ.radius_ok.2)
  refine ⟨⟨(z.1.val,z.2.val),mem_ball_zero_iff.mpr hr,hz⟩,rfl,?_⟩
  exact transportedH4OpenProduct_ret c cover z

/-- Two actual open patches cover the whole compact return, including its
normal wall and radial seam. Each patch uses the original parameters. -/
theorem native_open_patches_cover_full_compact_return [ChartedSpace (EuclideanHalfSpace 4) S₁]
    (c : ReturnedChartR3 ρ) (cover : Covered c) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) S₁, ∀ z : ThreadingContract.CompactHandle Q ρ.radius,
      let p : ℂ × ℂ := (z.1.val,z.2.val)
      (p ∈ e.source ∧ e p = c.returned.chart z) ∨
      (p ∈ ρ.targetFrame.frameExtension.source ∧
        ρ.targetFrame.frameExtension p = c.returned.chart z) := by
  obtain ⟨f,hf,hread⟩ := transportedH4OpenProduct_open_radial c cover
  let O := returnedInteriorDomain Q normalRadius
  letI : Nonempty O :=
    ⟨⟨(0,0),mem_ball_self (FiniteKinkPorts.outerRadius_pos _),
      mem_ball_self (ρ.radius_ok.1.trans ρ.radius_ok.2)⟩⟩
  letI : Nonempty S₁ := ⟨f (Classical.choice ‹Nonempty O›)⟩
  let inc := (O.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : O → ℂ × ℂ))
  let e := inc.symm.trans (hf.toOpenPartialHomeomorph f)
  refine ⟨e,?_⟩
  intro z
  dsimp only
  by_cases h : ρ.targetFrame.framed.cut < ‖z.1.val‖
  · exact Or.inr (native_frame_reads_full_return_collar c z h)
  · obtain ⟨w,hw,hr⟩ := hread z ((le_of_not_gt h).trans_lt ρ.targetFrame.framed.cut_lt)
    left
    rw [← hw]
    have hwin : w ∈ inc.source := by
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact mem_univ _
    have hv : w.val ∈ inc.target := inc.map_source hwin
    have hinv : inc.symm w.val = w := inc.left_inv hwin
    constructor
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hv,?_⟩
      change inc.symm w.val ∈ (hf.toOpenPartialHomeomorph f).source
      rw [hinv,IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact mem_univ _
    · change f (inc.symm w.val) = c.returned.chart z
      exact (congrArg f hinv).trans hr

end Poincare4D.R11F
