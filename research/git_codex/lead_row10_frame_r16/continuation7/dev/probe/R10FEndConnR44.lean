import R10FOneEndedR44
import R10FFrontierReadR42
import R10FProperR42
import ActualFrontierRimFiber

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualFrontier
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open CorrectedPresentation

/-- The retained part of `region T (N+1) v` in `FullHandle T`. -/
def regionRetained (T : LevelTree) (hT : NoTerminalVertices T) (N : ℕ)
    (v : Vertex T (N + 1)) : Set (FullHandle T) :=
  {x | x ∈ region T (N + 1) v ∧ ‖x.2.val‖ < normalRadius ∧
    x ∉ (ActualStableStage.definingData T hT).limitSet}

/-- Every `regionRetained T hT N v` meets the open normal shell `r₁ < ‖x.2‖ < normalRadius`. -/
theorem exists_mem_regionRetained_inter_annulus (T : LevelTree) (hT : NoTerminalVertices T)
    (N : ℕ) (v : Vertex T (N + 1)) {r₁ : ℝ} (hr₁ : r₁ < normalRadius) :
    (regionRetained T hT N v ∩
      {z : FullHandle T | r₁ < ‖z.2.val‖ ∧ ‖z.2.val‖ < normalRadius}).Nonempty := by
  let D := ActualStableStage.definingData T hT
  let q := T.kinkCount (N + 1) v
  obtain ⟨c₀, hc₀nn, hc₀_lt, hc₀_bound⟩ := region_child_base_bound T (N + 1) v
  let b0r : ℝ := (c₀ + outerRadius q) / 2
  have hb0_gt : c₀ < b0r := by dsimp [b0r]; linarith
  have hb0_lt : b0r < outerRadius q := by dsimp [b0r]; linarith
  have hb0_pos : 0 < b0r := hc₀nn.trans_lt hb0_gt
  have hb0_norm : ‖(b0r : ℂ)‖ = b0r := by rw [Complex.norm_real, Real.norm_of_nonneg hb0_pos.le]
  let b0 : closedBall (0 : ℂ) (outerRadius q) :=
    ⟨(b0r : ℂ), mem_closedBall_zero_iff.mpr (hb0_norm.symm ▸ hb0_lt.le)⟩
  have hnr_pos : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let pt (t : ℝ) : NodeHandle T (N + 1) v :=
    (b0, ⟨((max 0 (min t normalRadius) : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le hnr_pos.le (min_le_right _ _))⟩)
  let γ : ℝ → FullHandle T := fun t => nodeEmbedding T (N + 1) v (pt t)
  have hγ_cont : Continuous γ := by
    refine (nodeEmbedding T (N + 1) v).continuous.comp (continuous_const.prodMk ?_)
    exact (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _
  have hγ_off (t : ℝ) : γ t ∉ D.limitSet := fun hl =>
    hc₀_bound (pt t) (by change c₀ < ‖(b0r : ℂ)‖; rwa [hb0_norm]) (mem_iInter.mp hl (N + 1))
  have hγ0_lt : ‖(γ 0).2.val‖ < normalRadius := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (γ 0).2.property)
    intro he
    have hroot : γ 0 ∈ actualRootPositiveRim T :=
      ⟨region_succ_subset_unglued T N v (mem_range_self _), he⟩
    have hnorm := (actualNode_normalRim_iff T (N + 1) v (pt 0)
      (by change ‖(b0r : ℂ)‖ < outerRadius q; rwa [hb0_norm])).mp hroot
    have hpt0 : ‖((pt 0).2 : ℂ)‖ = 0 := by
      change ‖((max 0 (min 0 normalRadius) : ℝ) : ℂ)‖ = 0
      rw [min_eq_left hnr_pos.le, max_self, Complex.ofReal_zero, norm_zero]
    rw [hpt0] at hnorm
    exact hnr_pos.ne hnorm
  have hγ1_eq : ‖(γ normalRadius).2.val‖ = normalRadius := by
    have hpt1 : ‖((pt normalRadius).2 : ℂ)‖ = normalRadius := by
      change ‖((max 0 (min normalRadius normalRadius) : ℝ) : ℂ)‖ = normalRadius
      rw [min_self, max_eq_right hnr_pos.le, Complex.norm_real, Real.norm_of_nonneg hnr_pos.le]
    exact ((actualNode_normalRim_iff T (N + 1) v (pt normalRadius)
      (by change ‖(b0r : ℂ)‖ < outerRadius q; rwa [hb0_norm])).mpr hpt1).2
  let m0 : ℝ := max r₁ ‖(γ 0).2.val‖
  have hm0 : m0 < normalRadius := max_lt hr₁ hγ0_lt
  let target : ℝ := (m0 + normalRadius) / 2
  have ht_gt_r1 : r₁ < target :=
    lt_of_le_of_lt (le_max_left r₁ ‖(γ 0).2.val‖) (left_lt_add_div_two.mpr hm0)
  have ht_ge_0 : ‖(γ 0).2.val‖ ≤ target :=
    (le_max_right r₁ ‖(γ 0).2.val‖).trans (left_lt_add_div_two.mpr hm0).le
  have ht_lt_nr : target < normalRadius := add_div_two_lt_right.mpr hm0
  have hfn_cont : Continuous (fun t => ‖(γ t).2.val‖) :=
    (continuous_subtype_val.comp (continuous_snd.comp hγ_cont)).norm
  have hmem : target ∈ Icc (‖(γ 0).2.val‖) (‖(γ normalRadius).2.val‖) :=
    ⟨ht_ge_0, by rw [hγ1_eq]; exact ht_lt_nr.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hnr_pos.le hfn_cont.continuousOn hmem
  dsimp only at ht
  exact ⟨γ t, ⟨mem_range_self _, by rw [ht]; exact ht_lt_nr, hγ_off t⟩,
    by rw [ht]; exact ht_gt_r1, by rw [ht]; exact ht_lt_nr⟩

/-- `regionRetained T hT N v` is the increasing union of `subStage T (N+1) v K \ normalRim T`,
hence preconnected. -/
theorem isPreconnected_regionRetained (T : LevelTree) (hT : NoTerminalVertices T)
    (N : ℕ) (v : Vertex T (N + 1)) : IsPreconnected (regionRetained T hT N v) := by
  let D := ActualStableStage.definingData T hT
  have hEq : regionRetained T hT N v = ⋃ K : ℕ, subStage T (N + 1) v K \ normalRim T := by
    ext x
    constructor
    · rintro ⟨hxr, hxnr, hxlim⟩
      have hex : ∃ n, x ∉ ⋃ w : Vertex T (n + 1), D.region n w := by
        by_contra! hall
        exact hxlim (mem_iInter.mpr hall)
      obtain ⟨n, hn⟩ := hex
      have hst : x ∈ PlacementContractR3.stageSet T n := by
        by_contra hnot
        have hnot' : x ∈ (PlacementContractR3.stageSet T n)ᶜ := hnot
        rw [stageSet_compl_eq_openBase] at hnot'
        obtain ⟨w, hw⟩ := mem_iUnion.mp hnot'
        exact hn (mem_iUnion.mpr ⟨w, openBase_subset_region T (n + 1) w hw⟩)
      have hst' : x ∈ PlacementContractR3.stageSet T (N + 1 + n) :=
        PlacementContractR3.stageSet_mono T (by omega : n ≤ N + 1 + n) hst
      refine mem_iUnion.mpr ⟨n, ?_, hxnr.ne⟩
      rw [subStage_eq_region_inter_stageSet]
      exact ⟨hxr, hst'⟩
    · intro hx
      obtain ⟨K, hxSub, hxRim⟩ := mem_iUnion.mp hx
      have hxr := subStage_subset_region T (N + 1) v K hxSub
      have hxs := subStage_subset_stageSet T (N + 1) v K hxSub
      refine ⟨hxr, lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2.property) hxRim, fun hl => ?_⟩
      obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hl (N + 1 + K + 1))
      have hopen : x ∈ ⋃ u : Vertex T (N + 1 + K + 1), openBase T (N + 1 + K + 1) u :=
        mem_iUnion.mpr ⟨CassonGeometricControl.parent T (N + 1 + K + 1) w,
          region_child_subset_openBase T (N + 1 + K + 1) w hw⟩
      rw [← stageSet_compl_eq_openBase] at hopen
      exact hopen hxs
  rw [hEq]
  let q := T.kinkCount (N + 1) v
  obtain ⟨c₀, hc₀nn, hc₀_lt, hc₀_bound⟩ := region_child_base_bound T (N + 1) v
  let b0r : ℝ := (c₀ + outerRadius q) / 2
  have hb0_gt : c₀ < b0r := by dsimp [b0r]; linarith
  have hb0_lt : b0r < outerRadius q := by dsimp [b0r]; linarith
  have hb0_pos : 0 < b0r := hc₀nn.trans_lt hb0_gt
  have hb0_norm : ‖(b0r : ℂ)‖ = b0r := by rw [Complex.norm_real, Real.norm_of_nonneg hb0_pos.le]
  let pt0 : NodeHandle T (N + 1) v :=
    (⟨(b0r : ℂ), mem_closedBall_zero_iff.mpr (hb0_norm.symm ▸ hb0_lt.le)⟩,
     ⟨0, mem_closedBall_self (by norm_num [normalRadius])⟩)
  let x₀ := nodeEmbedding T (N + 1) v pt0
  have hx₀_stage : x₀ ∈ PlacementContractR3.stageSet T (N + 1) := by
    by_contra hnot
    have hnot' : x₀ ∈ (PlacementContractR3.stageSet T (N + 1))ᶜ := hnot
    rw [stageSet_compl_eq_openBase] at hnot'
    obtain ⟨u, hu⟩ := mem_iUnion.mp hnot'
    exact hc₀_bound pt0 (by change c₀ < ‖(b0r : ℂ)‖; rwa [hb0_norm])
      (mem_iUnion.mpr ⟨u, openBase_subset_region T (N + 2) u hu⟩)
  have hx₀_rim : x₀ ∉ normalRim T := by
    intro hrim
    have hroot : x₀ ∈ actualRootPositiveRim T :=
      ⟨region_succ_subset_unglued T N v (mem_range_self _), hrim⟩
    have h0 := (actualNode_normalRim_iff T (N + 1) v pt0
      (by change ‖(b0r : ℂ)‖ < outerRadius q; rwa [hb0_norm])).mp hroot
    change ‖(0 : ℂ)‖ = normalRadius at h0
    norm_num [normalRadius] at h0
  have hx₀_mem (K : ℕ) : x₀ ∈ subStage T (N + 1) v K \ normalRim T := by
    refine ⟨?_, hx₀_rim⟩
    rw [subStage_eq_region_inter_stageSet]
    exact ⟨mem_range_self pt0, PlacementContractR3.stageSet_mono T (Nat.le_add_right _ K) hx₀_stage⟩
  exact isPreconnected_iUnion ⟨x₀, mem_iInter.mpr hx₀_mem⟩
    (fun K => isPreconnected_subStage_sdiff_rim T hT N v K)

/-- In `D.K`, the open image `D.q '' interior (region T (N+1) v)` is open and contains
`D.q '' regionRetained T hT N v` as a dense subset. -/
theorem open_region_image_and_dense (T : LevelTree) (hT : NoTerminalVertices T)
    (N : ℕ) (v : Vertex T (N + 1)) :
    let D := ActualStableStage.definingData T hT
    IsOpen (D.q '' interior (region T (N + 1) v)) ∧
      D.q '' interior (region T (N + 1) v) ⊆ closure (D.q '' regionRetained T hT N v) := by
  intro D
  have hsat : D.q ⁻¹' (D.q '' interior (region T (N + 1) v)) = interior (region T (N + 1) v) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hrel := (defining_q_eq_iff_related hT y x).mp hxy.symm
      rcases hrel with rfl | hrel
      · exact hx
      · obtain ⟨w, hyw, hxw⟩ := hrel (N + 2)
        have hpar : CassonGeometricControl.parent T (N + 1) w = v := by
          by_contra hne
          exact disjoint_left.mp (disjoint_regions T (N + 1) hne)
            (region_nested T (N + 1) w hxw) (interior_subset hx)
        have hsub := wholeChildStrictNesting_holds T (N + 1) w hyw
        rwa [hpar] at hsub
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hOpen : IsOpen (D.q '' interior (region T (N + 1) v)) :=
    (isQuotientMap_quot_mk (r := D.relation)).isCoinducing.isOpen_preimage.mp
      (hsat.symm ▸ isOpen_interior)
  have hDense : D.q '' interior (region T (N + 1) v) ⊆ closure (D.q '' regionRetained T hT N v) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    have h_off : ∀ z ∈ interior (region T (N + 1) v), z ∉ D.limitSet → D.q z ∈ U →
        ∃ y ∈ regionRetained T hT N v, D.q y ∈ U := by
      intro z hz hzlim hzU
      have hlim_closed : IsClosed D.limitSet := by
        rw [definingData_limitSet_eq _ (ActualStableStage.region_eq hT), limitSet_eq]
        exact (actualRegions T).isClosed_limitSet
      let W := D.q ⁻¹' U ∩ interior (region T (N + 1) v) ∩ D.limitSetᶜ
      have hWopen : IsOpen W :=
        ((hU.preimage D.q.continuous).inter isOpen_interior).inter hlim_closed.isOpen_compl
      let f : closedBall (0 : ℂ) normalRadius → FullHandle T := fun w => (z.1, w)
      have hf : Continuous f := continuous_const.prodMk continuous_id
      let B : Set (closedBall (0 : ℂ) normalRadius) := {w | ‖w.val‖ < normalRadius}
      have hBcl : z.2 ∈ closure B := by
        rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
        have hB : Subtype.val '' B = ball (0 : ℂ) normalRadius := by
          ext c; constructor
          · rintro ⟨w, hw, rfl⟩; exact mem_ball_zero_iff.mpr hw
          · intro hc; exact ⟨⟨c, ball_subset_closedBall hc⟩, mem_ball_zero_iff.mp hc, rfl⟩
        rw [hB, closure_ball _ (by norm_num [normalRadius])]
        exact z.2.property
      obtain ⟨w, hwW, hwB⟩ := _root_.mem_closure_iff.mp hBcl (f ⁻¹' W) (hWopen.preimage hf) ⟨⟨hzU, hz⟩, hzlim⟩
      exact ⟨f w, ⟨interior_subset hwW.1.2, hwB, hwW.2⟩, hwW.1.1⟩
    by_cases hxl : x ∈ D.limitSet
    · have hl : x ∈ (actualRegions T).limitSet := by
        have h1 : D.limitSet = (actualRegions T).limitSet :=
          (definingData_limitSet_eq D (ActualStableStage.region_eq hT)).trans (limitSet_eq T)
        exact h1 ▸ hxl
      obtain ⟨b, hxb, _⟩ := (actualRegions T).exists_unique_branch hl
      have hbv : b.val (N + 1) = v := by
        by_contra hne
        exact disjoint_left.mp (disjoint_regions T (N + 1) hne)
          (mem_iInter.mp hxb (N + 1)) (interior_subset hx)
      have hqx : D.q ((actualRegions T).branchPoint b) = D.q x :=
        (defining_q_branchFiber_iff hT b x).mpr hxb
      have hu : (actualRegions T).branchFiber b ⊆ D.q ⁻¹' U := by
        intro y hy
        change D.q y ∈ U
        rw [← (defining_q_branchFiber_iff hT b y).mpr hy, hqx]
        exact hxU
      obtain ⟨d, hd⟩ := (actualRegions T).exists_region_subset_of_open b
        (hU.preimage D.q.continuous) hu
      let d' := max d (N + 1)
      obtain ⟨z, hzReg, hzStrict⟩ := exists_strictOffLimitRim_in_region hT d' (b.val (d' + 1))
      have hzU : D.q z ∈ U := hd ((actualRegions T).antitone_branch b (Nat.le_succ_of_le (le_max_left d (N + 1))) hzReg)
      have hzN2 : z ∈ region T (N + 2) (b.val (N + 2)) :=
        (actualRegions T).antitone_branch b (Nat.succ_le_succ (le_max_right d (N + 1))) hzReg
      have hzInt : z ∈ interior (region T (N + 1) v) := by
        have h1 := wholeChildStrictNesting_holds T (N + 1) (b.val (N + 2)) hzN2
        rw [b.property (N + 1), hbv] at h1
        exact h1
      obtain ⟨y, hy, hyU⟩ := h_off z hzInt hzStrict.2 hzU
      exact ⟨D.q y, hyU, y, hy, rfl⟩
    · obtain ⟨y, hy, hyU⟩ := h_off x hx hxl hxU
      exact ⟨D.q y, hyU, y, hy, rfl⟩
  exact ⟨hOpen, hDense⟩

end Poincare4D.R10F.R44
