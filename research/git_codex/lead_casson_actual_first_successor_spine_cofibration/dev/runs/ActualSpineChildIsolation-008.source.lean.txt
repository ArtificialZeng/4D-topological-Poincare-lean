import ActualSpineChildChart

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology
open SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient portRadius normalRadius)
open GlobalPlumbingInteriorCharts (localSource)
open FiniteKinkCoreGraph (AxisInterval centerParameter centerParameter_value intervalSetoid)
open FiniteKinkFundamentalGroup (quotientMap isQuotientMap_quotientMap)

private def aroundPinch {n : ℕ} (k : Fin n) : Set (AxisInterval n) :=
  {a | ∃ b : Bool, |(a:ℝ) - (centerParameter (k,b):ℝ)| < normalRadius}

private theorem aroundPinch_open {n : ℕ} (k : Fin n) : IsOpen (aroundPinch k) := by
  have he : aroundPinch k = ⋃ b : Bool, {a : AxisInterval n |
    |(a:ℝ) - (centerParameter (k,b):ℝ)| < normalRadius} := by ext; simp [aroundPinch]
  rw [he]
  exact isOpen_iUnion fun b =>
    isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const

private theorem center_mem_aroundPinch {n : ℕ} (k j : Fin n) (b : Bool) :
    centerParameter (j,b) ∈ aroundPinch k ↔ j = k := by
  constructor
  · rintro ⟨d,hd⟩
    by_contra h
    have hd' := FiniteKinkPorts.center_separation (j,b) (k,d)
      (fun e => h (congrArg Prod.fst e))
    rw [FiniteKinkPorts.center,FiniteKinkPorts.center,dist_eq_norm,← Complex.ofReal_sub,
      Complex.norm_real,← centerParameter_value,← centerParameter_value] at hd'
    exact (not_le_of_gt (hd.trans (by norm_num))) hd'
  · rintro rfl
    exact ⟨b,by norm_num [normalRadius]⟩

private theorem pinch_saturated {n : ℕ} (k : Fin n) :
    (quotientMap n) ⁻¹' ((quotientMap n) '' aroundPinch k) = aroundPinch k := by
  ext a
  constructor
  · rintro ⟨b,hb,h⟩
    have hr := Quotient.exact (s := intervalSetoid n) h
    rcases hr with rfl | ⟨j,d,hd,ha⟩
    · exact hb
    · rw [ha,center_mem_aroundPinch]
      rwa [hd,center_mem_aroundPinch] at hb
  · exact fun ha => ⟨a,ha,rfl⟩

private theorem aroundPinch_image_open {n : ℕ} (k : Fin n) :
    IsOpen ((quotientMap n) '' aroundPinch k) := by
  apply (isQuotientMap_quotientMap n).isCoinducing.isOpen_preimage.mp
  rw [pinch_saturated]
  exact aroundPinch_open k

private def radiusEnd (n : ℕ) : AxisInterval n :=
  ⟨FiniteKinkPorts.outerRadius n,neg_le_self (FiniteKinkPorts.outerRadius_pos n).le,le_rfl⟩

private theorem axisGraphEndpoint_parameter {n : ℕ} (g : Fin n → Bool) :
    axisGraphEndpoint g = quotientMap n (radiusEnd n) := by
  apply (FiniteKinkCoreGraph.intervalQuotientHomeomorph g).injective
  exact (Homeomorph.apply_symm_apply _ _).trans
    (FiniteKinkCoreGraph.intervalQuotientHomeomorph_apply g (radiusEnd n)).symm

private theorem radiusEnd_not_aroundPinch {n : ℕ} (k : Fin n) :
    radiusEnd n ∉ aroundPinch k := by
  rintro ⟨b,hb⟩
  have h := FiniteKinkPorts.norm_center_le (k,b)
  rw [FiniteKinkPorts.center,Complex.norm_real,← centerParameter_value] at h
  have h' := le_abs_self (centerParameter (k,b):ℝ)
  have hl := le_abs_self ((radiusEnd n:ℝ) - (centerParameter (k,b):ℝ))
  change |FiniteKinkPorts.outerRadius n - (centerParameter (k,b):ℝ)| < normalRadius at hb
  change FiniteKinkPorts.outerRadius n - (centerParameter (k,b):ℝ) ≤
    |FiniteKinkPorts.outerRadius n - (centerParameter (k,b):ℝ)| at hl
  change |(centerParameter (k,b):ℝ)| ≤ _ at h
  unfold FiniteKinkPorts.outerRadius normalRadius at *
  linarith

private def pinchFamily (T : LevelTree) (v : Vertex T 6)
    (w : BranchVertex T v 1) (k : Fin (FirstCount T v w)) : Set (FirstGraphFamily T v) :=
  (fun z : FiniteKinkCoreGraph.PinchedInterval (FirstCount T v w) =>
    (⟨w,z⟩ : FirstGraphFamily T v)) '' ((quotientMap (FirstCount T v w)) '' aroundPinch k)

variable (T : LevelTree) (v : Vertex T 6)
variable (w : BranchVertex T v 1) (k : Fin (FirstCount T v w))

private theorem pinchFamily_open : IsOpen (pinchFamily T v w k) :=
  isOpenMap_sigmaMk _ (aroundPinch_image_open k)

private theorem pinchFamily_off_tip {p : FirstGraphFamily T v}
    (hp : p ∈ pinchFamily T v w k) : p ∉ range (innerGraphTip T v) := by
  obtain ⟨z,hz,rfl⟩ := hp
  rintro ⟨u,hu⟩
  have he : u = w := congrArg Sigma.fst hu
  subst u
  have he : axisGraphEndpoint (FirstSign T v w) = z := eq_of_heq (Sigma.mk.inj hu).2
  subst z
  rw [axisGraphEndpoint_parameter] at hz
  apply radiusEnd_not_aroundPinch k
  rw [← pinch_saturated k]
  exact hz

private def graphPart : C(FirstGraphFamily T v,FirstChildComplex T v) :=
  ⟨adjunctionLower (i := collarArcFoot T v) (innerGraphTip T v),
    continuous_adjunctionLower _ _⟩

private theorem graphPart_pinches_open :
    IsOpen (graphPart T v '' pinchFamily T v w k) := by
  let U : Set (AdjunctionOffTrace.ParentAway (innerGraphTip T v)) :=
    Subtype.val ⁻¹' pinchFamily T v w k
  have hU : IsOpen U := (pinchFamily_open T v w k).preimage continuous_subtype_val
  let J := (firstChildComplexMap T v).comp (graphPart T v)
  have hJ : Injective J := (isClosedEmbedding_firstChildComplexMap T v).injective.comp
    (Manifold.Attachment.adjunctionLower_injective (collarArcFoot T v) (innerGraphTip T v)
      (fun _ _ h => congrArg Prod.fst h))
  have hclosed : IsClosed (range (innerGraphTip T v)) := by
    rw [← preimage_image_eq (range (innerGraphTip T v)) hJ]
    have hf : (J '' range (innerGraphTip T v)).Finite := (Set.finite_range _).image _
    exact hf.isClosed.preimage J.continuous
  have he := AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (collarArcFoot T v) (innerGraphTip T v)
    (fun _ _ h => congrArg Prod.fst h) hclosed
  have hEq : (AdjunctionOffTrace.parentAwayMap (collarArcFoot T v) (innerGraphTip T v)) '' U =
      graphPart T v '' pinchFamily T v w k := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.val,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,pinchFamily_off_tip T v w k hp⟩,hp,rfl⟩
  rw [← hEq]
  exact he.isOpenMap _ hU

private theorem graphPart_pinches_off_tip {p : FirstChildComplex T v}
    (hp : p ∈ graphPart T v '' pinchFamily T v w k) :
    p ∉ range (firstChildComplexTip T v) := by
  obtain ⟨z,hz,rfl⟩ := hp
  rintro ⟨u,hu⟩
  change adjunctionCell (collarArcFoot T v) (innerGraphTip T v) (u,1) =
    adjunctionLower (i := collarArcFoot T v) (innerGraphTip T v) z at hu
  obtain ⟨a,ha,_⟩ := (Manifold.Attachment.adjunctionCell_eq_lower_iff (collarArcFoot T v) (innerGraphTip T v)
    (fun _ _ h => congrArg Prod.fst h) (u,1) z).mp hu
  exact entryOne_ne_zero (congrArg Prod.snd ha).symm

private theorem firstLeaf_injective : Injective (firstParentTreeLeaf T v) := by
  intro a b h
  have h' := congrArg (firstParentTreeMap T v) h
  change firstParentEntryFamily T v (a,0) = firstParentEntryFamily T v (b,0) at h'
  exact congrArg Prod.fst (firstParentEntryFamily_injective T v h')

private theorem firstSuccessor_pinches_open :
    IsOpen (firstSuccessorChildCell T v '' (graphPart T v '' pinchFamily T v w k)) := by
  let U : Set (AdjunctionOffTrace.ParentAway (firstChildComplexTip T v)) :=
    Subtype.val ⁻¹' (graphPart T v '' pinchFamily T v w k)
  have hU : IsOpen U := (graphPart_pinches_open T v w k).preimage continuous_subtype_val
  let J := firstChildComplexMap T v
  have hclosed : IsClosed (range (firstChildComplexTip T v)) := by
    rw [← preimage_image_eq (range (firstChildComplexTip T v))
      (isClosedEmbedding_firstChildComplexMap T v).injective]
    have hf : (J '' range (firstChildComplexTip T v)).Finite := (Set.finite_range _).image _
    exact hf.isClosed.preimage J.continuous
  have he := AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (firstParentTreeLeaf T v)
    (firstChildComplexTip T v) (firstLeaf_injective T v) hclosed
  have hEq : (AdjunctionOffTrace.parentAwayMap (firstParentTreeLeaf T v) (firstChildComplexTip T v)) '' U =
      firstSuccessorChildCell T v '' (graphPart T v '' pinchFamily T v w k) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.val,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,graphPart_pinches_off_tip T v w k hp⟩,hp,rfl⟩
  rw [← hEq]
  exact he.isOpenMap _ hU

/-- The full physical graph near a child pinch has only the two original
branches, in the transported native plumbing chart. -/
theorem firstChildPinch_graph_neighborhood :
    ∃ U : Set (Branch T v 1), IsOpen U ∧
      (∀ q : localSource, q.val = 0 → firstChildPinchChart T v w k q ∈ U) ∧
      U ⊆ range (firstChildPinchChart T v w k) ∧
      (∀ q : localSource, firstChildPinchChart T v w k q ∈ U →
        firstChildPinchChart T v w k q ∈ range (firstSuccessorComplexMap T v) →
          ∃ (b : Bool) (u : ℝ), q.val = firstChildPinchCoord T v w k b u) := by
  let V := firstSuccessorChildCell T v '' (graphPart T v '' pinchFamily T v w k)
  obtain ⟨U,hU,hpre⟩ :=
    (isClosedEmbedding_firstSuccessorComplexMap T v).isEmbedding.isInducing.isOpen_iff.mp
      (firstSuccessor_pinches_open T v w k)
  let O := U ∩ range (firstChildPinchChart T v w k)
  refine ⟨O,hU.inter (firstChildPinchChart_openEmbedding T v w k).isOpen_range,?_,
    inter_subset_right,?_⟩
  · intro q hq
    let a := centerParameter (k,false)
    have ha : |(a:ℝ) - (centerParameter (k,false):ℝ)| < normalRadius := by
      norm_num [a,normalRadius]
    have hx := firstChildGraph_pinch_read T v w k false a ha
    have hh : (firstChildPinchCoord T v w k false ((a:ℝ)-(centerParameter (k,false):ℝ))) = q.val := by
      rw [hq, firstChildPinchCoord_real]
      simp [a]
    obtain ⟨p,hp,hcoord⟩ : ∃ p : localSource,
        firstSuccessorComplexMap T v (firstSuccessorGraphCell T v ⟨w,quotientMap _ a⟩) =
          firstChildPinchChart T v w k p ∧
        p.val = firstChildPinchCoord T v w k false ((a:ℝ) - (centerParameter (k,false):ℝ)) :=
      ⟨_,hx,rfl⟩
    have hqp : p = q := Subtype.ext (hcoord.trans hh)
    rw [hqp] at hp
    refine ⟨?_,⟨q,rfl⟩⟩
    rw [← hp]
    have hG : firstSuccessorGraphCell T v ⟨w,quotientMap _ a⟩ ∈ V := by
      exact ⟨_,⟨_,⟨_,⟨a,⟨false,ha⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact (Set.ext_iff.mp hpre _).mpr hG
  · rintro q hq ⟨x,hx⟩
    have hxU : x ∈ (firstSuccessorComplexMap T v) ⁻¹' U := by
      change firstSuccessorComplexMap T v x ∈ U
      rw [hx]
      exact hq.1
    have hG : x ∈ V := (Set.ext_iff.mp hpre x).mp hxU
    obtain ⟨_,⟨_,⟨_,⟨a,⟨b,ha⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hG
    have he := (firstChildGraph_pinch_read T v w k b a ha).symm.trans hx
    exact ⟨b,_,(congrArg Subtype.val ((firstChildPinchChart_openEmbedding T v w k).injective he)).symm⟩


private theorem pinchCoord_norm (b : Bool) (u : ℝ) :
    ‖firstChildPinchCoord T v w k b u‖ = |u| := by
  rw [firstChildPinchCoord_real]
  cases b <;> simp [Prod.norm_def,abs_nonneg]

private theorem pinchParameter_mem (b : Bool) (u : ℝ) (hu : |u| < normalRadius) :
    (centerParameter (k,b):ℝ) + u ∈ AxisInterval (FirstCount T v w) := by
  have h := FiniteKinkPorts.norm_center_le (k,b)
  rw [FiniteKinkPorts.center,Complex.norm_real,← centerParameter_value] at h
  change |(centerParameter (k,b):ℝ)| ≤ _ at h
  have ht := abs_add_le (centerParameter (k,b):ℝ) u
  apply abs_le.mp
  change |(centerParameter (k,b):ℝ) + u| ≤ FiniteKinkPorts.outerRadius (FirstCount T v w)
  unfold normalRadius at hu
  unfold FiniteKinkPorts.outerRadius
  linarith

/-- In an open four-dimensional chart about the actual pinch, the physical
graph is exactly the cross formed by the two real coordinate axes. -/
theorem firstChildPinch_exact_cross_neighborhood :
    ∃ r : ℝ, 0 < r ∧
      ∃ hB : Metric.ball (0:Ambient) r ⊆ localSource,
        ∃ F : C(Metric.ball (0:Ambient) r,Branch T v 1),
          IsOpenEmbedding F ∧
          (∀ q, F q = firstChildPinchChart T v w k ⟨q.val,hB q.property⟩) ∧
          (∀ q, F q ∈ range (firstSuccessorComplexMap T v) ↔
            ∃ (b : Bool) (u : ℝ), q.val = firstChildPinchCoord T v w k b u) := by
  obtain ⟨U,hU,hzero,_,hline⟩ := firstChildPinch_graph_neighborhood T v w k
  let O := Subtype.val '' ((firstChildPinchChart T v w k) ⁻¹' U)
  have hO : IsOpen O := GlobalPlumbingInteriorCharts.isOpen_localSource.isOpenMap_subtype_val _
    (hU.preimage (firstChildPinchChart T v w k).continuous)
  have h0 : (0:Ambient) ∈ localSource := by
    left
    norm_num [KinkyPlumbing.tube,portRadius,normalRadius]
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp hO 0 ⟨⟨0,h0⟩,hzero _ rfl,rfl⟩
  let s := min r normalRadius
  have hs : 0 < s := lt_min hr (by norm_num [normalRadius])
  have hsO : Metric.ball (0:Ambient) s ⊆ O :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hrO
  have hB : Metric.ball (0:Ambient) s ⊆ localSource := by
    rintro z hz
    obtain ⟨q,_,rfl⟩ := hsO hz
    exact q.property
  let E : C(Metric.ball (0:Ambient) s,localSource) :=
    ⟨fun q => ⟨q.val,hB q.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hE : IsOpenEmbedding E := IsOpenEmbedding.of_comp (⇑E)
    GlobalPlumbingInteriorCharts.isOpen_localSource.isOpenEmbedding_subtypeVal
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  refine ⟨s,hs,hB,(firstChildPinchChart T v w k).comp E,
    (firstChildPinchChart_openEmbedding T v w k).comp hE,fun _ => rfl,?_⟩
  intro q
  change firstChildPinchChart T v w k (E q) ∈ range _ ↔
    ∃ (b : Bool) (u : ℝ), q.val = firstChildPinchCoord T v w k b u
  constructor
  · obtain ⟨p,hp,hpq⟩ := hsO q.property
    have heq : p = E q := Subtype.ext (show p.val = (E q).val from hpq)
    exact hline (E q) (heq ▸ hp)
  · rintro ⟨b,u,hqu⟩
    have hu : |u| < normalRadius := by
      have h := mem_ball_zero_iff.mp q.property
      rw [hqu,pinchCoord_norm T v w k] at h
      exact h.trans_le (min_le_right _ _)
    let a : AxisInterval (FirstCount T v w) :=
      ⟨(centerParameter (k,b):ℝ)+u,pinchParameter_mem T v w k b u hu⟩
    have ha_eq : (a:ℝ) - (centerParameter (k,b):ℝ) = u := add_sub_cancel_left _ _
    have ha : |(a:ℝ) - (centerParameter (k,b):ℝ)| < normalRadius := by rwa [ha_eq]
    have h := firstChildGraph_pinch_read T v w k b a ha
    refine ⟨_,h.trans (congrArg (firstChildPinchChart T v w k) (Subtype.ext ?_))⟩
    exact (congrArg (firstChildPinchCoord T v w k b) ha_eq).trans hqu.symm


/-- Every point of the selected closed branch, including each of the
displayed chart images and all their homotopy values, misses the original
marked root torus. -/
theorem firstBranch_avoids_rootMark (z : Branch T v 1)
    (a : PlacementContractR3.RootTorus T) :
    z.val ≠ PlacementContractR3.rootMark T 7 a := by
  intro h
  have hx := branch_subset_region T v 1 z
  have hv := (congrArg (fun x : PlacementContractR3.Stage T 7 => x.val) h).trans
    (rootMark_val T 7 a)
  exact rootOuter_not_mem_firstLevel T a
    (hv ▸ CassonDesignRealization.ArbitraryTree.InfiniteCorrected.antitone_levelSet T
      (by decide : 1 ≤ 6) (mem_iUnion.mpr ⟨v,hx⟩))

end Poincare4D.ActualMitosis
