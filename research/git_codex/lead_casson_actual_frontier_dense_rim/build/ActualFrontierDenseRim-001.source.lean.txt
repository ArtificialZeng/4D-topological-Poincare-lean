import ActualFrontierRimSections

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Metric Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 (FullHandle)
open CassonDesignRealization.ArbitraryTree
open ActualStableStage (definingData region_eq)
open CorrectedPresentation (definingData_limitSet_eq limitSet_eq definingQuotientT2)
open ActualSignedRamifiedDesignBridge (unglued)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)

variable {T : LevelTree} (hT : NoTerminalVertices T)

/-- The original normal rim with strict root base, away from all end fibres. -/
def strictOffLimitRim : Set (FullHandle T) :=
  (normalRim T ∩ unglued (rootKinks T)) \ (definingData T hT).limitSet

private theorem region_succ_subset_root_unglued (T : LevelTree) :
    ∀ (d : ℕ) (v : Vertex T (d+1)), region T (d+1) v ⊆ unglued (rootKinks T) := by
  intro d
  induction d with
  | zero =>
    intro v
    have hv := rootVertex_unique T (CassonGeometricControl.parent T 0 v)
    have hs := region_child_subset_openBase T 0 v
    rw [hv] at hs
    change region T 1 v ⊆ id '' unglued (rootKinks T) at hs
    simpa only [image_id] using hs
  | succ d ih =>
    intro v
    exact (region_nested T (d+1) v).trans (ih (CassonGeometricControl.parent T (d+1) v))

/-- The corner of the original node misses *all* caps in the next original
level because the caps lie in the parent's open base and sibling regions
are disjoint. In the root the corner lies on the strict positive rim. -/
theorem exists_strictOffLimitRim_in_region (d : ℕ) (v : Vertex T (d+1)) :
    (region T (d+1) v ∩ strictOffLimitRim hT).Nonempty := by
  let q := T.kinkCount (d+1) v
  have hb : ‖(outerRadius q : ℂ)‖ = outerRadius q := by
    rw [Complex.norm_real, Real.norm_of_nonneg (outerRadius_pos q).le]
  have hn : ‖(normalRadius : ℂ)‖ = normalRadius := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [normalRadius])]
  let z : NodeHandle T (d+1) v :=
    (⟨(outerRadius q : ℂ),mem_closedBall_zero_iff.mpr hb.le⟩,
      ⟨(normalRadius : ℂ),mem_closedBall_zero_iff.mpr hn.le⟩)
  let x := nodeEmbedding T (d+1) v z
  have hxr : x ∈ region T (d+1) v := mem_range_self z
  refine ⟨x,hxr,⟨nodeEmbedding_closed_normalRim T (d+1) v z hn,
    region_succ_subset_root_unglued T d v hxr⟩,?_⟩
  intro hx
  rw [definingData_limitSet_eq _ (region_eq hT), limitSet_eq] at hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp (mem_iInter.mp hx (d+1+1))
  let a := CassonGeometricControl.parent T (d+1) w
  have hpar : a = v := by
    by_contra hne
    exact disjoint_left.mp (disjoint_regions T (d+1) hne)
      (region_nested T (d+1) w hw) hxr
  have hbase : x ∈ openBase T (d+1) v := by
    have h := region_child_subset_openBase T (d+1) w hw
    change x ∈ openBase T (d+1) a at h
    rwa [hpar] at h
  obtain ⟨y,hy,hyx⟩ := hbase
  have he : y = z := (isClosedEmbedding_nodeEmbedding T (d+1) v).injective hyx
  change ‖(y.1 : ℂ)‖ < outerRadius q at hy
  rw [he] at hy
  change ‖(outerRadius q : ℂ)‖ < outerRadius q at hy
  rw [hb] at hy
  exact (lt_irrefl (outerRadius q)) hy

private theorem originalRim_strictBase_in_open (x : normalRim T)
    (U : Set ((definingData T hT).K)) (hU : IsOpen U)
    (hx : (definingData T hT).q x.val ∈ U) (hxl : x.val ∉ (definingData T hT).limitSet) :
    ∃ y ∈ strictOffLimitRim hT, (definingData T hT).q y ∈ U := by
  let D := definingData T hT
  let R := outerRadius (rootKinks T)
  let f : closedBall (0 : ℂ) R → FullHandle T := fun b => (b,x.val.2)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hclosed : IsClosed D.limitSet := by
    rw [definingData_limitSet_eq _ (region_eq hT), limitSet_eq]
    exact (actualRegions T).isClosed_limitSet
  let V := (D.q ∘ f) ⁻¹' U ∩ f ⁻¹' D.limitSetᶜ
  have hV : IsOpen V := (hU.preimage (D.q.continuous.comp hf)).inter (hclosed.isOpen_compl.preimage hf)
  let B : Set (closedBall (0 : ℂ) R) := {b | ‖(b : ℂ)‖ < R}
  have hB : (Subtype.val : closedBall (0 : ℂ) R → ℂ) '' B = ball 0 R := by
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact mem_ball_zero_iff.mpr ha
    · intro hb
      exact ⟨⟨b,ball_subset_closedBall hb⟩,mem_ball_zero_iff.mp hb,rfl⟩
  have hbcl : x.val.1 ∈ closure B := by
    rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image, hB,
      closure_ball _ (outerRadius_pos (rootKinks T)).ne']
    exact x.val.1.property
  obtain ⟨b,hbV,hbB⟩ := _root_.mem_closure_iff.mp hbcl V hV ⟨hx,hxl⟩
  exact ⟨f b,⟨⟨x.property,hbB⟩,hbV.2⟩,hbV.1⟩

/-- All positive-frontier points, including the collapsed ends and the
attaching corner, are in the closure of off-limit strict positive rim points. -/
theorem closure_q_strictOffLimitRim :
    closure ((definingData T hT).q '' strictOffLimitRim hT) =
      (definingData T hT).positiveFrontier := by
  let D := definingData T hT
  let : T2Space D.K := definingQuotientT2 _ (region_eq hT)
  have hR : IsClosed (D.q '' normalRim T) :=
    ((isClosed_normalRim T).isCompact.image D.q.continuous).isClosed
  rw [positiveFrontier_eq_q_normalRim hT]
  apply Subset.antisymm
  · exact closure_minimal (image_mono fun _ hx => hx.1.1) hR
  · rintro _ ⟨x,hxr,rfl⟩
    apply _root_.mem_closure_iff.mpr
    intro U hU hxU
    by_cases hxl : x ∈ D.limitSet
    · have hl : x ∈ (actualRegions T).limitSet := by
        simpa only [D, definingData_limitSet_eq _ (region_eq hT), limitSet_eq] using hxl
      obtain ⟨b,hxb,_⟩ := (actualRegions T).exists_unique_branch hl
      have hqx : D.q ((actualRegions T).branchPoint b) = D.q x :=
        (defining_q_branchFiber_iff hT b x).mpr hxb
      have hu : (actualRegions T).branchFiber b ⊆ D.q ⁻¹' U := by
        intro y hy
        change D.q y ∈ U
        rw [← (defining_q_branchFiber_iff hT b y).mpr hy, hqx]
        exact hxU
      obtain ⟨d,hd⟩ := (actualRegions T).exists_region_subset_of_open b
        (hU.preimage D.q.continuous) hu
      obtain ⟨y,hyRegion,hy⟩ := exists_strictOffLimitRim_in_region hT d (b.val (d+1))
      exact ⟨D.q y,hd ((actualRegions T).antitone_branch b (Nat.le_succ d) hyRegion),⟨y,hy,rfl⟩⟩
    · obtain ⟨y,hy,hyU⟩ := originalRim_strictBase_in_open hT ⟨x,hxr⟩ U hU hxU hxl
      exact ⟨D.q y,hyU,⟨y,hy,rfl⟩⟩

theorem closure_q_offLimitRim :
    closure ((definingData T hT).q '' (normalRim T \ (definingData T hT).limitSet)) =
      (definingData T hT).positiveFrontier := by
  let D := definingData T hT
  let : T2Space D.K := definingQuotientT2 _ (region_eq hT)
  rw [positiveFrontier_eq_q_normalRim hT]
  apply Subset.antisymm
  · exact closure_minimal (image_mono sdiff_subset)
      ((isClosed_normalRim T).isCompact.image D.q.continuous).isClosed
  · rw [← positiveFrontier_eq_q_normalRim hT, ← closure_q_strictOffLimitRim hT]
    exact closure_mono (image_mono fun _ hx => ⟨hx.1.1,hx.2⟩)

end Poincare4D.ActualFrontier
