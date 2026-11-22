import H2NWallChartCore

/-! T4(a): native smooth charts on the walls and rims of all four short slabs
at every index including zero on the R2 layout, and assembly of the complete
`CorneredPiece` atlases for `Yplus` and `Qplus` on `jointLayoutR2`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem bottomStrip_zero_bdry (q : P) :
    bottomStrip U (q,collarZero) ∈ cylinderBoundary U :=
  Or.inl ⟨q,Subtype.ext (Prod.ext rfl (Subtype.ext (by change (0:ℝ) = (0:ℝ)/8; norm_num)))⟩

private theorem topStrip_zero_bdry (q : U) :
    topStrip U (q,collarZero) ∈ cylinderBoundary U :=
  Or.inr ⟨q,Subtype.ext (Prod.ext rfl (Subtype.ext (by change (1:ℝ) = 1 - (0:ℝ)/8; norm_num)))⟩

/-- Native smooth chart at ANY wall or rim point of ANY short slab on R2,
for all four roles and every index including zero. -/
theorem slab_wall_rim_chartR2 (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    {T : Set (W U)} (x : T) (hw : MarkSlabWallPointOf (designedFitR2 O) i j x.val)
    (hg : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ (slabTriadOf (designedFitR2 O) i j).carrier) :
    HasMarkChart x := by
  let D := designedFitR2 O
  obtain ⟨p,hp,a,ha,hx⟩ := hw
  have hpb : p ∈ baseOf D i j := (baseOf_compact D i j).isClosed.frontier_subset hp
  have hps : p ∈ endBases U (slabSide O i j) := baseOf_side D i j hpb
  obtain ⟨f,hf0,hdf,hfsm,hfread⟩ := joint_slab_base_regular_germOf D i j
    (fun _ hi => hi ▸ designedFitR2_zero_no_extra O) hp
  have hd0 : 0 < (shortDepth O i : ℝ) := shortDepth_pos O i
  have hd2 : (shortDepth O i : ℝ) < 2 := mark_slab_depth_lt_two O i
  have ha2 : (a:ℝ) < 2 := lt_of_le_of_lt (show (a:ℝ) ≤ (shortDepth O i : ℝ) from ha.2) hd2
  cases hs : slabSide O i j
  · rw [hs] at hps
    obtain ⟨p₀,rfl⟩ := hps
    let g : W U → ℝ := fun y => f (Sum.inl (basePt (U := U) y))
    have hgx : g (bottomStrip U (p₀,a)) = 0 := hf0
    have hgsm : ∀ᶠ y in 𝓝 (bottomStrip U (p₀,a)), ContMDiffAt nativeModel 𝓘(ℝ) ∞ g y := by
      have ht : Tendsto (fun y : W U => (Sum.inl (basePt (U := U) y) : P ⊕ U))
          (𝓝 (bottomStrip U (p₀,a))) (𝓝 (Sum.inl p₀)) :=
        (continuous_inl.comp (basePt_smooth (U := U)).continuous).continuousAt
      filter_upwards [ht.eventually hfsm] with y hy
      exact hy.comp y ((ContMDiff.inl.comp (basePt_smooth (U := U))).contMDiffAt)
    have hreg : mvfderiv 𝓘(ℝ,Euclidean4) (fun q => g (bottomStrip U (q,a))) p₀ ≠ 0 := by
      have hfd := hfsm.self_of_nhds.mdifferentiableAt (by simp)
      have hcomp := (hfd.hasMFDerivAt.comp p₀ (hasMFDerivAt_inl (M' := U))).mfderiv
      intro h0
      change mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (f ∘ Sum.inl) p₀ = 0 at h0
      rw [h0] at hcomp
      exact hdf (ContinuousLinearMap.ext fun v =>
        (congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v) hcomp).symm)
    have hread : ∀ᶠ y in 𝓝 (bottomStrip U (p₀,a)),
        y ∈ T ↔ 0 ≤ g y ∧ 0 ≤ 1 - slabHeight O i j y := by
      have hlev : level U (bottomStrip U (p₀,a)) < 1/4 := by
        change (a:ℝ)/8 < 1/4; linarith
      have ht : Tendsto (fun y : W U => (Sum.inl (basePt (U := U) y) : P ⊕ U))
          (𝓝 (bottomStrip U (p₀,a))) (𝓝 (Sum.inl p₀)) :=
        (continuous_inl.comp (basePt_smooth (U := U)).continuous).continuousAt
      have hg' : ∀ᶠ y in 𝓝 (bottomStrip U (p₀,a)),
          y ∈ T ↔ y ∈ (slabTriadOf D i j).carrier := by
        have hx' : x.val = bottomStrip U (p₀,a) := hx
        rwa [← hx']
      filter_upwards [hg',(isOpen_Iio.preimage (continuous_level U)).mem_nhds hlev,
        ht.eventually hfread] with y hy hyl hyf
      rw [hy]
      have hyl' : level U y < 1/4 := hyl
      have hy0 : 0 ≤ level U y := y.val.2.property.1
      let ay : WidthTwo := ⟨8 * level U y,⟨by linarith,by linarith⟩⟩
      have hyb : y = (boundaryCollar U).map (Sum.inl (basePt (U := U) y),ay) :=
        Subtype.ext (Prod.ext rfl (Subtype.ext (by change level U y = (8 * level U y)/8; ring)))
      have hsh : slabHeight O i j y = (ay : ℝ) / (shortDepth O i : ℝ) := by
        simp [slabHeight,stripDepth,hs,ay]
      rw [hsh,sub_nonneg,div_le_iff₀ hd0,one_mul]
      change y ∈ (boundaryCollar U).map '' (baseOf D i j ×ˢ Icc collarZero (shortDepth O i)) ↔ _
      conv_lhs => rw [hyb]
      rw [(boundaryCollar U).embedding.injective.mem_set_image]
      exact ⟨fun h => ⟨hyf.1 h.1,h.2.2⟩,fun h => ⟨hyf.2 h.1,ay.property.1,h.2⟩⟩
    exact slab_wall_rim_chart_general O i j x p₀ a ha.2 (bottomStrip U) (bottomStrip_smooth U)
      hx bottomStrip_zero_bdry
      (fun q b => by
        simp only [slabHeight,stripDepth,hs,bottomStrip_level]
        ring)
      (fun hap => slab_indoor_not_boundary (p := Sum.inl p₀) hap ha2)
      g hgx hgsm (fun _ _ => rfl) hreg hread
  · rw [hs] at hps
    obtain ⟨u₀,rfl⟩ := hps
    let g : W U → ℝ := fun y => f (Sum.inr (capPt u₀ y))
    have hxU : topStrip U (u₀,a) ∈ backedByCap U := u₀.property
    have hcu : capPt u₀ (topStrip U (u₀,a)) = u₀ :=
      Subtype.ext (capPt_val u₀ hxU)
    have hgx : g (topStrip U (u₀,a)) = 0 := by
      change f (Sum.inr (capPt u₀ (topStrip U (u₀,a)))) = 0
      rw [hcu]; exact hf0
    have htop_cap (q : U) (b : WidthTwo) : capPt u₀ (topStrip U (q,b)) = q :=
      Subtype.ext (capPt_val u₀ q.property)
    have ht_top : Tendsto (fun y : W U => (Sum.inr (capPt u₀ y) : P ⊕ U))
        (𝓝 (topStrip U (u₀,a))) (𝓝 (Sum.inr u₀)) := by
      have hc : ContinuousAt ((Sum.inr : U → P ⊕ U) ∘ capPt u₀) (topStrip U (u₀,a)) :=
        (continuous_inr (X := P)).continuousAt.comp (capPt_smoothAt u₀ hxU).continuousAt
      rwa [ContinuousAt,Function.comp_apply,hcu] at hc
    have hgsm : ∀ᶠ y in 𝓝 (topStrip U (u₀,a)), ContMDiffAt nativeModel 𝓘(ℝ) ∞ g y := by
      filter_upwards [(backedByCap_open U).mem_nhds hxU,ht_top.eventually hfsm] with y hyU hy
      exact hy.comp y (ContMDiff.inr.contMDiffAt.comp y (capPt_smoothAt u₀ hyU))
    have hreg : mvfderiv 𝓘(ℝ,Euclidean4) (fun q : U => g (topStrip U (q,a))) u₀ ≠ 0 := by
      have hfd := hfsm.self_of_nhds.mdifferentiableAt (by simp)
      have hcomp := (hfd.hasMFDerivAt.comp u₀ (hasMFDerivAt_inr (M := P))).mfderiv
      have he : (fun q : U => g (topStrip U (q,a))) = f ∘ Sum.inr :=
        funext (fun q => by change f (Sum.inr (capPt u₀ (topStrip U (q,a)))) = f (Sum.inr q); rw [htop_cap])
      rw [he]
      intro h0
      change mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (f ∘ Sum.inr) u₀ = 0 at h0
      rw [h0] at hcomp
      exact hdf (ContinuousLinearMap.ext fun v =>
        (congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v) hcomp).symm)
    have hread : ∀ᶠ y in 𝓝 (topStrip U (u₀,a)),
        y ∈ T ↔ 0 ≤ g y ∧ 0 ≤ 1 - slabHeight O i j y := by
      have hlev : 3/4 < level U (topStrip U (u₀,a)) := by
        change 3/4 < 1 - (a:ℝ)/8; linarith
      have hg' : ∀ᶠ y in 𝓝 (topStrip U (u₀,a)),
          y ∈ T ↔ y ∈ (slabTriadOf D i j).carrier := by
        have hx' : x.val = topStrip U (u₀,a) := hx
        rwa [← hx']
      filter_upwards [hg',(backedByCap_open U).mem_nhds hxU,
        (isOpen_Ioi.preimage (continuous_level U)).mem_nhds hlev,
        ht_top.eventually hfread] with y hy hyU hyl hyf
      rw [hy]
      have hyl' : 3/4 < level U y := hyl
      have hy1 : level U y ≤ 1 := y.val.2.property.2
      let ay : WidthTwo := ⟨8 * (1 - level U y),⟨by linarith,by linarith⟩⟩
      have hyb : y = (boundaryCollar U).map (Sum.inr (capPt u₀ y),ay) := by
        apply Subtype.ext
        apply Prod.ext
        · exact (capPt_val u₀ hyU).symm
        · apply Subtype.ext; change level U y = 1 - (8 * (1 - level U y))/8; ring
      have hsh : slabHeight O i j y = (ay : ℝ) / (shortDepth O i : ℝ) := by
        simp [slabHeight,stripDepth,hs,ay]
      rw [hsh,sub_nonneg,div_le_iff₀ hd0,one_mul]
      change y ∈ (boundaryCollar U).map '' (baseOf D i j ×ˢ Icc collarZero (shortDepth O i)) ↔ _
      conv_lhs => rw [hyb]
      rw [(boundaryCollar U).embedding.injective.mem_set_image]
      exact ⟨fun h => ⟨hyf.1 h.1,h.2.2⟩,fun h => ⟨hyf.2 h.1,ay.property.1,h.2⟩⟩
    exact slab_wall_rim_chart_general O i j x u₀ a ha.2 (topStrip U) (topStrip_smooth U)
      hx topStrip_zero_bdry
      (fun q b => by
        simp only [slabHeight,stripDepth,hs,topStrip_level]
        ring)
      (fun hap => slab_indoor_not_boundary (p := Sum.inr u₀) hap ha2)
      g hgx hgsm (fun q b => by
        change f (Sum.inr (capPt u₀ (topStrip U (q,b)))) = f (Sum.inr (capPt u₀ (topStrip U (q,a))))
        rw [htop_cap,htop_cap])
      hreg hread

private theorem slab_germ_in_layout {O : AnchoredOutput seed} (D : FitFamily O) (i : ℕ)
    {j k : SlabRole} (hjk : j ≠ k) {S : Set (W U)} (hS : IsCompact S)
    (hfree : S ⊆ freeBand O i) {x : W U} (hx : x ∈ (slabTriadOf D i j).carrier) :
    ∀ᶠ y in 𝓝 x, y ∈ S ∪ ((slabTriadOf D i j).carrier ∪ (slabTriadOf D i k).carrier) ↔
      y ∈ (slabTriadOf D i j).carrier := by
  have hs : x ∉ S := fun h => disjoint_left.1 (freeBand_off_slabOf D i j) (hfree h) hx
  have hk : x ∉ (slabTriadOf D i k).carrier :=
    fun h => disjoint_left.1 (slab_carriers_pairwiseOf D i hjk) hx h
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hs,
    (slabTriadOf D i k).compact.isClosed.isOpen_compl.mem_nhds hk] with y hyS hyK
  exact (or_iff_right hyS).trans (or_iff_left hyK)

private theorem wall_mem_slab {O : AnchoredOutput seed} (D : FitFamily O) (i : ℕ) (j : SlabRole)
    {x : W U} (hw : MarkSlabWallPointOf D i j x) : x ∈ (slabTriadOf D i j).carrier := by
  obtain ⟨p,hp,a,ha,rfl⟩ := hw
  exact ⟨(p,a),⟨(baseOf_compact D i j).isClosed.frontier_subset hp,ha⟩,rfl⟩

/-- T4(a): native smooth charts on every wall and rim of both Y⁺ short slabs
at every index including zero, on the R2 layout. -/
theorem joint_y_wall_chartR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutR2 O B X).Yplus i).carrier)
    (hx : MarkSlabWallPointOf (designedFitR2 O) i .yAway x.val ∨
      MarkSlabWallPointOf (designedFitR2 O) i .yToward x.val) :
    HasMarkChart x := by
  let S := (rawMotionAt O i).finish '' rawY O i
  have hS : IsCompact S := (rawY_compact O i).image (finish_continuous (rawMotionAt O i))
  have hSf : S ⊆ freeBand O i := by
    rintro y ⟨z,hz,rfl⟩
    exact (rawMotionAt O i).free 1 (smoothImage_free O i
      (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le) hz)
  rcases hx with hw | hw
  · exact slab_wall_rim_chartR2 O i .yAway x hw
      (slab_germ_in_layout (designedFitR2 O) i (k := .yToward) (by decide) hS hSf
        (wall_mem_slab _ i .yAway hw))
  · refine slab_wall_rim_chartR2 O i .yToward x hw ?_
    filter_upwards [slab_germ_in_layout (designedFitR2 O) i (k := .yAway) (by decide) hS hSf
      (wall_mem_slab _ i .yToward hw)] with y hy
    exact (or_congr Iff.rfl or_comm).trans hy

/-- T4(a): native smooth charts on every wall and rim of both Q⁺ short slabs
at every index including zero, on the R2 layout. -/
theorem joint_q_wall_chartR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutR2 O B X).Qplus i).carrier)
    (hx : MarkSlabWallPointOf (designedFitR2 O) i .qAway x.val ∨
      MarkSlabWallPointOf (designedFitR2 O) i .qToward x.val) :
    HasMarkChart x := by
  let S := (rawMotionAt O i).finish '' rawQ O i
  have hS : IsCompact S := (rawQ_compact O i).image (finish_continuous (rawMotionAt O i))
  have hSf : S ⊆ freeBand O i := by
    rintro y ⟨z,hz,rfl⟩
    exact (rawMotionAt O i).free 1 (smoothImage_free O i
      (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le) hz)
  rcases hx with hw | hw
  · exact slab_wall_rim_chartR2 O i .qAway x hw
      (slab_germ_in_layout (designedFitR2 O) i (k := .qToward) (by decide) hS hSf
        (wall_mem_slab _ i .qAway hw))
  · refine slab_wall_rim_chartR2 O i .qToward x hw ?_
    filter_upwards [slab_germ_in_layout (designedFitR2 O) i (k := .qAway) (by decide) hS hSf
      (wall_mem_slab _ i .qToward hw)] with y hy
    exact (or_congr Iff.rfl or_comm).trans hy

/-- T4(a) complete for Y⁺: smooth cornered-piece atlas on `(jointLayoutR2 O B X).Yplus i`
at every index `i` (including 0). -/
theorem joint_y_pieceR2_nonempty (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (CorneredPiece ((jointLayoutR2 O B X).Yplus i).carrier) :=
  joint_y_piece_of_slab_wall_chartsR2 O B X i (joint_y_wall_chartR2 O B X i)

/-- T4(a) complete for Q⁺: smooth cornered-piece atlas on `(jointLayoutR2 O B X).Qplus i`
at every index `i` (including 0). -/
theorem joint_q_pieceR2_nonempty (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (CorneredPiece ((jointLayoutR2 O B X).Qplus i).carrier) :=
  joint_q_piece_of_slab_wall_chartsR2 O B X i (joint_q_wall_chartR2 O B X i)

end Poincare4D.H2N
