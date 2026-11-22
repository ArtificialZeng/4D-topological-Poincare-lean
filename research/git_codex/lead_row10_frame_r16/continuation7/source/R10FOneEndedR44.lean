import R10FLocalBoxesR44

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualFrontier
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (antitone_levelSet)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ParentCollarLead.PCE (Half3 halfCoordinates)
open R42 R43

theorem region_succ_subset_unglued (T : LevelTree) (N : ℕ) (v : Vertex T (N + 1)) :
    region T (N + 1) v ⊆ ActualSignedRamifiedDesignBridge.unglued (rootKinks T) := by
  induction N with
  | zero =>
    have h := region_child_subset_openBase T 0 v
    rw [FiniteBranchingPlumbingTower.rootVertex_unique T (CassonGeometricControl.parent T 0 v)] at h
    exact h.trans (by
      change id '' ActualSignedRamifiedDesignBridge.unglued (rootKinks T) ⊆ _
      simp only [image_id, Subset.rfl])
  | succ n ih =>
    exact (region_nested T (n + 1) v).trans (ih (CassonGeometricControl.parent T (n + 1) v))

/-- Every finite sub-tower `subStage T (N+1) v K` stays connected after deleting `normalRim T`. -/
theorem isPreconnected_subStage_sdiff_rim (T : LevelTree) (hT : NoTerminalVertices T)
    (N : ℕ) (v : Vertex T (N + 1)) (K : ℕ) :
    IsPreconnected (subStage T (N + 1) v K \ normalRim T) := by
  let D := ActualStableStage.definingData T hT
  let m := N + 1 + K
  let G := D.smoothStage m
  apply isPreconnected_sdiff_of_local
    (by have hpc : IsPathConnected (subStage T (N + 1) v K) := isPathConnected_subStage T (N + 1) v K
        exact hpc.isConnected.isPreconnected)
  intro x hx
  have hxs : x ∈ PlacementContractR3.stageSet T m := subStage_subset_stageSet T (N + 1) v K hx
  by_cases hopen : x ∈ openBase T (N + 1) v
  · letI := G.charts
    letI := G.manifold
    let xs : Stage T m := ⟨x, hxs⟩
    let e := (chartAt (EuclideanHalfSpace 4) xs).trans halfCoordinates.toOpenPartialHomeomorph
    let Ustage : Set (Stage T m) := e.source ∩ (Subtype.val ⁻¹' openBase T (N + 1) v)
    have hUstage : IsOpen Ustage :=
      e.open_source.inter ((isOpen_openBase T (N + 1) v).preimage continuous_subtype_val)
    have hxsU : xs ∈ Ustage := ⟨⟨mem_chart_source _ xs, mem_univ _⟩, hopen⟩
    have hVopen : IsOpen (e '' Ustage) := e.isOpen_image_of_subset_source hUstage inter_subset_left
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hVopen (e xs) ⟨xs, hxsU, rfl⟩
    let B : Set Half3 := ball (e xs).1 δ ×ˢ {t : Ici (0 : ℝ) | |t.val - (e xs).2.val| < δ}
    let P : Set Half3 := ball (e xs).1 δ ×ˢ {t : Ici (0 : ℝ) | 0 < t.val ∧ |t.val - (e xs).2.val| < δ}
    obtain ⟨hBopen, heB, hPpre, hBdense⟩ := half3_box_pos_preconnected_dense (e xs) hδ
    have hBsub : B ⊆ e '' Ustage := by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      apply hδball
      rw [Metric.mem_ball]
      change max (dist u (e xs).1) |t.val - (e xs).2.val| < δ
      exact max_lt (mem_ball.mp hu) ht
    have hBtar : B ⊆ e.target := hBsub.trans (by rintro _ ⟨y, hy, rfl⟩; exact e.map_source hy.1)
    let Wstage : Set (Stage T m) := e.symm '' B
    have hWstage_open : IsOpen Wstage := e.isOpen_image_symm_of_subset_target hBopen hBtar
    have hWstage_sub : Wstage ⊆ Ustage := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hBsub hz
      rw [← hyz, e.left_inv hy.1]
      exact hy
    obtain ⟨W0, hW0, hW0eq⟩ := isOpen_induced_iff.mp hWstage_open
    let W := W0 ∩ openBase T (N + 1) v
    have hWopen : IsOpen W := hW0.inter (isOpen_openBase T (N + 1) v)
    have hW_eq : W ∩ subStage T (N + 1) v K = Subtype.val '' Wstage := by
      ext y
      constructor
      · rintro ⟨⟨hyW0, hyOpen⟩, hySub⟩
        let ys : Stage T m := ⟨y, subStage_subset_stageSet T (N + 1) v K hySub⟩
        exact ⟨ys, (Set.ext_iff.mp hW0eq ys).mp hyW0, rfl⟩
      · rintro ⟨ys, hys, rfl⟩
        have hysU := hWstage_sub hys
        have hySub : ys.val ∈ subStage T (N + 1) v K := by
          rw [subStage_eq_region_inter_stageSet]
          exact ⟨openBase_subset_region T (N + 1) v hysU.2, ys.property⟩
        exact ⟨⟨(Set.ext_iff.mp hW0eq ys).mpr hys, hysU.2⟩, hySub⟩
    have hxW : x ∈ W := by
      have hxWs : xs ∈ Wstage := ⟨e xs, heB, e.left_inv hxsU.1⟩
      exact (hW_eq ▸ ⟨xs, hxWs, rfl⟩ : x ∈ W ∩ subStage T (N + 1) v K).1
    have hPsub : Subtype.val '' (e.symm '' P) ⊆ (W ∩ subStage T (N + 1) v K) \ normalRim T := by
      rintro _ ⟨ys, ⟨z, hzP, rfl⟩, rfl⟩
      have hzB : z ∈ B := ⟨hzP.1, hzP.2.2⟩
      have hysU : e.symm z ∈ Ustage := hWstage_sub ⟨z, hzB, rfl⟩
      refine ⟨hW_eq ▸ ⟨e.symm z, ⟨z, hzB, rfl⟩, rfl⟩, ?_⟩
      intro hrim
      have hnotb : e.symm z ∉ physicalBoundary T m := by
        rw [physicalBoundary_iff_chart_height G xs hysU.1.1]
        have hez : e (e.symm z) = z := e.right_inv (hBtar hzB)
        change (e (e.symm z)).2.val ≠ 0
        rw [hez]
        exact hzP.2.1.ne'
      exact (stage_interior_normal_lt G hnotb).ne hrim
    have hPsubB : P ⊆ B := fun _ hz => ⟨hz.1, hz.2.2⟩
    have hP_pre' : IsPreconnected (Subtype.val '' (e.symm '' P)) :=
      (hPpre.image e.symm (e.continuousOn_symm.mono (hPsubB.trans hBtar))).image Subtype.val
        continuous_subtype_val.continuousOn
    have hW_cl : W ∩ subStage T (N + 1) v K ⊆ closure (Subtype.val '' (e.symm '' P)) := by
      rw [hW_eq]
      rintro _ ⟨ys, ⟨z, hzB, rfl⟩, rfl⟩
      have h1 : e.symm z ∈ closure (e.symm '' P) := by
        rw [_root_.mem_closure_iff]
        intro O hO hmem
        have hinv : IsOpen (B ∩ e.symm ⁻¹' O) :=
          (e.continuousOn_symm.mono hBtar).isOpen_inter_preimage hBopen hO
        obtain ⟨w, ⟨hwB, hwO⟩, hwP⟩ := _root_.mem_closure_iff.mp (hBdense hzB) _ hinv ⟨hzB, hmem⟩
        exact ⟨e.symm w, hwO, w, hwP, rfl⟩
      exact image_closure_subset_closure_image continuous_subtype_val ⟨e.symm z, h1, rfl⟩
    refine ⟨W, hWopen, hxW, ?_, hW_cl.trans (closure_mono hPsub)⟩
    exact hP_pre'.subset_closure hPsub (sdiff_subset.trans hW_cl)
  · let q := T.kinkCount (N + 1) v
    let emb := nodeEmbedding T (N + 1) v
    obtain ⟨z, rfl⟩ : x ∈ range emb := subStage_subset_region T (N + 1) v K hx
    have hz_norm : ‖z.1.val‖ = outerRadius q := by
      apply le_antisymm (mem_closedBall_zero_iff.mp z.1.property)
      apply le_of_not_gt
      intro hlt
      exact hopen ⟨z, hlt, rfl⟩
    obtain ⟨c₀, hc₀nn, hc₀_lt, hc₀_bound⟩ := region_child_base_bound T (N + 1) v
    let U_node : Set (NodeHandle T (N + 1) v) := {w | c₀ < ‖w.1.val‖}
    have hU_open : IsOpen U_node :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst).norm
    have hU_in_sub : emb '' U_node ⊆ subStage T (N + 1) v K := by
      rintro _ ⟨w, hw, rfl⟩
      rw [subStage_eq_region_inter_stageSet]
      refine ⟨mem_range_self w, ?_⟩
      by_contra hnot
      rw [← mem_compl_iff, stageSet_compl_eq_openBase] at hnot
      obtain ⟨u, hu⟩ := mem_iUnion.mp hnot
      have hlev : emb w ∈ CassonDesignRealization.ArbitraryTree.InfiniteCorrected.levelSet T (N + 2) :=
        antitone_levelSet T (by omega : N + 2 ≤ m + 1)
          (mem_iUnion.mpr ⟨u, openBase_subset_region T (m + 1) u hu⟩)
      exact hc₀_bound w hw hlev
    have hEmb := (isClosedEmbedding_nodeEmbedding T (N + 1) v).isEmbedding
    have hU_reg_open : IsOpen (hEmb.toHomeomorph '' U_node) :=
      hEmb.toHomeomorph.isOpenMap _ hU_open
    obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp hU_reg_open
    have hW_reg : W ∩ region T (N + 1) v = emb '' U_node := by
      ext y; constructor
      · rintro ⟨hyW, hyR⟩
        obtain ⟨w, hw, hwq⟩ := (Set.ext_iff.mp hWeq ⟨y, hyR⟩).mp hyW
        exact ⟨w, hw, congrArg Subtype.val hwq⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(Set.ext_iff.mp hWeq ⟨emb w, mem_range_self w⟩).mpr ⟨w, hw, rfl⟩, mem_range_self w⟩
    have hW_sub : W ∩ subStage T (N + 1) v K = emb '' U_node := by
      apply Subset.antisymm
      · exact (inter_subset_inter_right W (subStage_subset_region T (N + 1) v K)).trans hW_reg.le
      · intro y hy; exact ⟨(hW_reg.symm.subset hy).1, hU_in_sub hy⟩
    have hxW : emb z ∈ W :=
      (hW_reg.symm.subset ⟨z, by change c₀ < ‖z.1.val‖; rwa [hz_norm], rfl⟩).1
    obtain ⟨hP_pre, hU_cl⟩ := outer_collar_preconnected_dense (R := outerRadius q) hc₀nn hc₀_lt
    let P_node : Set (NodeHandle T (N + 1) v) :=
      {a | c₀ < ‖a.val‖ ∧ ‖a.val‖ < outerRadius q} ×ˢ {b | ‖b.val‖ < normalRadius}
    have hP_sub : emb '' P_node ⊆ (W ∩ subStage T (N + 1) v K) \ normalRim T := by
      rintro _ ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, rfl⟩
      refine ⟨hW_sub ▸ ⟨w, hw1, rfl⟩, ?_⟩
      intro hrim
      exact hw3.ne ((actualNode_normalRim_iff T (N + 1) v w hw2).mp
        ⟨region_succ_subset_unglued T N v (mem_range_self w), hrim⟩)
    have hW_cl : W ∩ subStage T (N + 1) v K ⊆ closure (emb '' P_node) := by
      rw [hW_sub]
      exact (image_mono hU_cl).trans (image_closure_subset_closure_image emb.continuous)
    refine ⟨W, hWopen, hxW, ?_, hW_cl.trans (closure_mono hP_sub)⟩
    exact (hP_pre.image emb emb.continuous.continuousOn).subset_closure hP_sub (sdiff_subset.trans hW_cl)

end Poincare4D.R10F.R44
