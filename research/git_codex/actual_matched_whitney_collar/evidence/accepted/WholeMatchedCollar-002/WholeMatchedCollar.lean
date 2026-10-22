import LensPatchPaste

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open SmoothSignedWhitneyBoundaries
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem whole_patch_open {δ η : ℝ} (hs : η≤1/12) : IsOpen (wholePatch δ η) :=
  ((corner_patches_open hs).1.union (corner_patches_open hs).2).union
    ((edge_patches_open δ η).1.union (edge_patches_open δ η).2)

theorem whole_patch_edges {δ η t : ℝ} (hd : 0<δ) (hη : 0<η) (ht : t∈Icc (0:ℝ) 1) :
    diam t∈wholePatch δ η ∧ upper t∈wholePatch δ η := by
  by_cases h0 : t<η/8
  · have H := corner_edge_zero ht h0
    exact ⟨Or.inl (Or.inl H.1),Or.inl (Or.inl H.2)⟩
  by_cases h1 : 1-t<η/8
  · have H := corner_edge_one ht h1
    exact ⟨Or.inl (Or.inr H.1),Or.inl (Or.inr H.2)⟩
  have H := middle_edges_in_patches hd hη (le_of_not_gt h0) (le_of_not_gt h1)
  exact ⟨Or.inr (Or.inl H.1),Or.inr (Or.inr H.2)⟩

theorem whole_patch_frontier {δ η : ℝ} (hd : 0<δ) (hη : 0<η) :
    frontier lens⊆wholePatch δ η := by
  intro z hz
  obtain ⟨t,ht|ht⟩ := CollarFillingInsertion.frontier_lens_edges hz
  · rw [ht]; exact (whole_patch_edges hd hη t.property).1
  · rw [ht]; exact (whole_patch_edges hd hη t.property).2

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Construct the ORIGINAL WholeCollar from the actual two completed edges.
All four whole-map overlaps and derivative rank have already been proved. -/
theorem two_edges_whole_collar {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
    (E : TwoMatchedEdges O T Q S a b A γL γR) : Nonempty (WholeCollar O T Q S a b A) := by
  obtain ⟨H,hH0,hH1,hHL,hHU,hHs,hHr⟩ := two_edges_paste E
  have h0 := corner_zero_pullback O T Q S a b E.F.C₀
  have h1 := corner_one_pullback O T Q S a b E.F.C₁
  have hc0 : E.F.width/16≤E.F.C₀.width := by linarith [E.F.width_zero,E.F.width_pos]
  have hc1 : E.F.width/16≤E.F.C₁.width := by linarith [E.F.width_one,E.F.width_pos]
  have hg0 : ∀z∈openSquare (E.F.width/16),H (cornerSourceZero z)=E.F.C₀.map z := by
    intro z hz
    exact (hH0 ⟨z,hz,rfl⟩).trans (h0.2.2 z (openSquare_mono hc0 hz))
  have hg1 : ∀z∈openSquare (E.F.width/16),H (cornerSourceOne z)=E.F.C₁.map z := by
    intro z hz
    exact (hH1 ⟨z,hz,rfl⟩).trans (h1.2.2 z (openSquare_mono hc1 hz))
  have hleft : ∀ t∈Icc (0:ℝ) 1,H (diam t)=A.arcs.leftExtension t := by
    intro t ht
    by_cases hz : t<E.F.width/8
    · have hs : (t,0)∈openSquare (E.F.width/16) := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.1,E.F.width_pos]
      have he : cornerSourceZero (t,0)=diam t := by ext <;> simp [cornerSourceZero,diam]
      rw [←he,hg0 _ hs]
      exact E.F.C₀.patch.first_edge t (by rw [abs_of_nonneg ht.1]; linarith [E.F.width_zero,E.F.C₀.width_le_radius])
    by_cases ho : 1-t<E.F.width/8
    · have hs : (1-t,0)∈openSquare (E.F.width/16) := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.2,E.F.width_pos]
      have he : cornerSourceOne (1-t,0)=diam t := by ext <;> simp [cornerSourceOne,diam]
      rw [←he,hg1 _ hs]
      simpa only [sub_sub_cancel] using E.F.C₁.patch.first_edge (1-t)
        (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [E.F.width_one,E.F.C₁.width_le_radius])
    have hm := middle_edges_in_patches E.width_pos E.F.width_pos (le_of_not_gt hz) (le_of_not_gt ho)
    rw [hHL hm.1]
    change E.lower.map (lowerRibbonSource.symm (diam t))=_
    rw [←(ribbon_sources_edge t).1,lowerRibbonSource.symm_apply_apply]
    exact (E.lower.edge t (by constructor <;> linarith [E.F.width_pos])).trans (E.F.left_arc t)
  have hright : ∀ t∈Icc (0:ℝ) 1,H (upper t)=A.arcs.rightExtension t := by
    intro t ht
    by_cases hz : t<E.F.width/8
    · have hs : (0,t)∈openSquare (E.F.width/16) := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.1,E.F.width_pos]
      have he : cornerSourceZero (0,t)=upper t := by ext <;> simp [cornerSourceZero,upper]
      rw [←he,hg0 _ hs]
      exact E.F.C₀.patch.second_edge t (by rw [abs_of_nonneg ht.1]; linarith [E.F.width_zero,E.F.C₀.width_le_radius])
    by_cases ho : 1-t<E.F.width/8
    · have hs : (0,1-t)∈openSquare (E.F.width/16) := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.2,E.F.width_pos]
      have he : cornerSourceOne (0,1-t)=upper t := by ext <;> simp [cornerSourceOne,upper] <;> ring
      rw [←he,hg1 _ hs]
      simpa only [sub_sub_cancel] using E.F.C₁.patch.second_edge (1-t)
        (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [E.F.width_one,E.F.C₁.width_le_radius])
    have hm := middle_edges_in_patches E.width_pos E.F.width_pos (le_of_not_gt hz) (le_of_not_gt ho)
    rw [hHU hm.2]
    change E.upper.map (upperRibbonSource.symm (upper t))=_
    rw [←(ribbon_sources_edge t).2,upperRibbonSource.symm_apply_apply]
    exact (E.upper.edge t (by constructor <;> linarith [E.F.width_pos])).trans (E.F.right_arc t)
  refine ⟨{ neighborhood := wholePatch E.width E.F.width
            open_neighborhood := whole_patch_open E.F.width_small
            frontier_in := whole_patch_frontier E.width_pos E.F.width_pos
            map := H
            smooth := hHs
            rank := hHr
            left := hleft
            right := hright
            corners := ?_ }⟩
  constructor
  · exact ⟨E.F.C₀.chart,E.F.C₀.radius,E.F.width/16,E.F.C₀.map,
      div_pos E.F.width_pos (by norm_num),hc0.trans E.F.C₀.width_le_radius,E.F.C₀.patch,
      (corner_patches_open E.F.width_small).1,(fun _ hz=>Or.inl (Or.inl hz)),hg0⟩
  · exact ⟨E.F.C₁.chart,E.F.C₁.radius,E.F.width/16,E.F.C₁.map,
      div_pos E.F.width_pos (by norm_num),hc1.trans E.F.C₁.width_le_radius,E.F.C₁.patch,
      (corner_patches_open E.F.width_small).2,(fun _ hz=>Or.inl (Or.inr hz)),hg1⟩

/-- Frozen original retained-network target: a complete actual collar is
constructed, without a supplied successful joined map/rank/overlap/collar. -/
theorem actualMatchedCollarTarget_holds : actualMatchedCollarTarget O T Q S a b := by
  intro Idx Jdx f g e d L R hf hg hfactual hgactual i j A hL hR
  obtain ⟨E⟩ := retained_network_two_complete_matched_edges O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  exact two_edges_whole_collar O T Q S a b E

end Poincare4D.ActualMatchedWhitneyCollar
