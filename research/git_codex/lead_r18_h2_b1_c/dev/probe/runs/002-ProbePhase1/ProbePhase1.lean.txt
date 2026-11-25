import H2NA3R2
import B1XGroups
import B1XRawGroups

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap FundamentalGroupoid

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X DifferentialGeometry.Topology

/-! ## Part 1: Universal `RelTriad` corner retractions, `faceMaps_on_jointR2`, and `b1_on_jointR2_of` -/

private theorem continuous_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ x, x ∈ A ∪ B)
    {f : X → Y} (cfA : Continuous (A.restrict f)) (cfB : Continuous (B.restrict f)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro K hK
  have h1 : f ⁻¹' K = Subtype.val '' (A.restrict f ⁻¹' K) ∪ Subtype.val '' (B.restrict f ⁻¹' K) := by
    ext x; constructor
    · intro hx; rcases hAB x with ha | hb
      · exact Or.inl ⟨⟨x, ha⟩, hx, rfl⟩
      · exact Or.inr ⟨⟨x, hb⟩, hx, rfl⟩
    · rintro (⟨⟨_, _⟩, hx, rfl⟩ | ⟨⟨_, _⟩, hx, rfl⟩) <;> exact hx
  rw [h1]
  exact (hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage cfA)).union
    (hB.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage cfB))

private def segToEnd (e₀ : unitInterval) : C(unitInterval × unitInterval, unitInterval) where
  toFun q :=
    ⟨(1 - (q.1 : ℝ)) * (e₀ : ℝ) + (q.1 : ℝ) * (q.2 : ℝ),
      ⟨add_nonneg (mul_nonneg (sub_nonneg.2 q.1.property.2) e₀.property.1)
          (mul_nonneg q.1.property.1 q.2.property.1),
       by nlinarith [q.1.property.1, q.1.property.2, e₀.property.2, q.2.property.2]⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun q : unitInterval × unitInterval => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun q : unitInterval × unitInterval => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).mul continuous_const).add (h1.mul h2)

private theorem segToEnd_zero (e₀ s : unitInterval) : segToEnd e₀ (0, s) = e₀ :=
  Subtype.ext (by change (1 - (0 : ℝ)) * (e₀ : ℝ) + (0 : ℝ) * (s : ℝ) = (e₀ : ℝ); ring)

private theorem segToEnd_one (e₀ s : unitInterval) : segToEnd e₀ (1, s) = s :=
  Subtype.ext (by change (1 - (1 : ℝ)) * (e₀ : ℝ) + (1 : ℝ) * (s : ℝ) = (s : ℝ); ring)

private theorem segToEnd_self (e₀ t : unitInterval) : segToEnd e₀ (t, e₀) = e₀ :=
  Subtype.ext (by change (1 - (t : ℝ)) * (e₀ : ℝ) + (t : ℝ) * (e₀ : ℝ) = (e₀ : ℝ); ring)

section Context
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def triadEndRetraction (Z : RelTriad U) (F : Set (W U)) (hF_in : F ⊆ Z.carrier)
    (hF_comp : IsCompact F) (e₀ : unitInterval)
    (hside_end : ∀ x : Z.side, x.val ∈ F ↔ (Z.side_chart x).2 = e₀) :
    CornerRetractionR2 Z F hF_in := by
  classical
  let R : Set Z.carrier := {x : Z.carrier | x.val ∈ F ∪ Z.side}
  let sideMove : C(unitInterval × Z.side, Z.carrier) :=
    ⟨fun q =>
      let w := Z.side_chart.symm ((Z.side_chart q.2).1, segToEnd e₀ (q.1, (Z.side_chart q.2).2))
      ⟨w.val, Z.side_in w.property⟩,
     ((continuous_subtype_val.comp (Z.side_chart.symm.continuous.comp
        ((continuous_fst.comp (Z.side_chart.continuous.comp continuous_snd)).prodMk
          ((segToEnd e₀).continuous.comp (continuous_fst.prodMk
            (continuous_snd.comp (Z.side_chart.continuous.comp continuous_snd))))))).subtype_mk _)⟩
  let Hfun : unitInterval × R → Z.carrier := fun q =>
    if hs : q.2.val.val ∈ Z.side then sideMove (q.1, ⟨q.2.val.val, hs⟩) else q.2.val
  have hHF : ∀ q : unitInterval × R, q.2.val.val ∈ F → Hfun q = q.2.val := fun q hf => by
    dsimp only [Hfun]
    by_cases hs : q.2.val.val ∈ Z.side
    · rw [dif_pos hs]
      apply Subtype.ext
      change (Z.side_chart.symm ((Z.side_chart ⟨q.2.val.val, hs⟩).1,
        segToEnd e₀ (q.1, (Z.side_chart ⟨q.2.val.val, hs⟩).2))).val = q.2.val.val
      rw [(hside_end ⟨q.2.val.val, hs⟩).1 hf, segToEnd_self, ← (hside_end ⟨q.2.val.val, hs⟩).1 hf,
        Prod.mk.eta, Z.side_chart.symm_apply_apply]
    · exact dif_neg hs
  let AF : Set (unitInterval × R) := {q | q.2.val.val ∈ F}
  let AS : Set (unitInterval × R) := {q | q.2.val.val ∈ Z.side}
  have hAF : IsClosed AF := hF_comp.isClosed.preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hAS : IsClosed AS := Z.side_compact.isClosed.preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcov : ∀ q : unitInterval × R, q ∈ AF ∪ AS := fun q => q.2.property
  have hcontF : Continuous (AF.restrict Hfun) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).congr fun q =>
      (hHF q.val q.property).symm
  have hcontS : Continuous (AS.restrict Hfun) := by
    have hc : Continuous (fun q : AS => sideMove (q.val.1, ⟨q.val.2.val.val, q.property⟩)) :=
      sideMove.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    exact hc.congr fun q => (dif_pos q.property).symm
  have hH_cont : Continuous Hfun := continuous_of_closed_cover hAF hAS hcov hcontF hcontS
  let Hmap : C(unitInterval × R, Z.carrier) := ⟨Hfun, hH_cont⟩
  have hzero_mem : ∀ x : R, (Hmap (0, x)).val ∈ F := fun x => by
    change (Hfun (0, x)).val ∈ F; dsimp only [Hfun]
    by_cases hs : x.val.val ∈ Z.side
    · rw [dif_pos hs]
      let w := Z.side_chart.symm ((Z.side_chart ⟨x.val.val, hs⟩).1, segToEnd e₀ (0, (Z.side_chart ⟨x.val.val, hs⟩).2))
      change w.val ∈ F
      refine (hside_end w).2 ?_
      change (Z.side_chart (Z.side_chart.symm _)).2 = e₀
      rw [Z.side_chart.apply_symm_apply, segToEnd_zero]
    · rw [dif_neg hs]; exact x.property.resolve_right hs
  let ret : C(R, F) :=
    ⟨fun x => ⟨(Hmap (0, x)).val, hzero_mem x⟩,
     (continuous_subtype_val.comp (Hmap.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine
    { region := R
      contains := fun a _ => Or.inl a.property
      retract := ret
      fixes := fun a => Subtype.ext (congrArg Subtype.val (hHF (0, ⟨inc F Z.carrier hF_in a, Or.inl a.property⟩) a.property))
      deform :=
        { toFun := Hmap
          map_zero_left := fun x => Subtype.ext rfl
          map_one_left := fun x => by
            change Hfun (1, x) = x.val; dsimp only [Hfun]
            by_cases hs : x.val.val ∈ Z.side
            · rw [dif_pos hs]; apply Subtype.ext
              change (Z.side_chart.symm ((Z.side_chart ⟨x.val.val, hs⟩).1,
                segToEnd e₀ (1, (Z.side_chart ⟨x.val.val, hs⟩).2))).val = x.val.val
              rw [segToEnd_one, Prod.mk.eta, Z.side_chart.symm_apply_apply]
            · exact dif_neg hs } }

def triadLowerRetraction (Z : RelTriad U) : CornerRetractionR2 Z Z.lower Z.lower_in :=
  triadEndRetraction Z Z.lower Z.lower_in Z.lower_compact 0 Z.side_lower

def triadUpperRetraction (Z : RelTriad U) : CornerRetractionR2 Z Z.upper Z.upper_in :=
  triadEndRetraction Z Z.upper Z.upper_in Z.upper_compact 1 Z.side_upper

private theorem rawY_cap_lower_in_lower_or_side (O : AnchoredOutput seed) (i : ℕ)
    {y : W U} (hy : y ∈ capAt O i (ySpec O i).lowerEnd (rawY O i)) :
    y ∈ (ySpec O i).rawMarking.lower ∪ (ySpec O i).rawMarking.side := by
  by_cases hcr : y ∈ (ySpec O i).lowBand.crop
  · right
    have hn := ySpec_upperCut_pos O i
    let j := ((ySpec O i).lowerEnd, (ySpec O i).upperCut)
    let B := chosenBox O i j hn
    let hC := (chosenClearance_spec O i j).2.2
    have hband : (ySpec O i).lowBand =
        sideBandOfBox B hC true (fun _ hz hg hf => (ySpec O i).readUpper _ hC hz hg hf) := by
      dsimp only [ChamberSpec.lowBand]; rw [dite_eq_left hn]
    have hcr' : y ∈ B.localBox.region ∧ B.depths.cut y ∈ Ioo (-B.radius) B.radius := by
      rwa [hband] at hcr
    have hf_le : B.depths.cut y ≤ 0 :=
      ((rawYQZ_read B.depths hC (B.source_within hcr'.1)).1.1 hy.1).2
    have hy_side : y ∈ (ySpec O i).lowBand.mark.side := by
      rw [hband]; dsimp only [sideBandOfBox, productMarking]
      let K := ridgeAt O i j
      let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
      let l := bevelLine true B.radius
      let t : unitInterval := ⟨1 + B.depths.cut y / B.radius,
        ⟨by have hdiv := div_le_div_of_nonneg_right hcr'.2.1.le B.radius_pos.le
            rw [neg_div, div_self B.radius_pos.ne'] at hdiv; linarith,
         by have : B.depths.cut y / B.radius ≤ 0 := div_nonpos_of_nonpos_of_nonneg hf_le B.radius_pos.le
            linarith⟩⟩
      let E := B.localBox.prodChart
      have hEy : E y = ((E y).1, l t) := Prod.ext rfl (Prod.ext (by
        change B.depths.cut y = B.radius * ((1 + B.depths.cut y / B.radius) - 1)
        field_simp [B.radius_pos.ne']; ring) hy.2)
      exact ⟨((E y).1, t), by change E.symm ((E y).1, l t) = y; rw [← hEy, E.left_inv hcr'.1]⟩
    exact Or.inl hy_side
  · exact Or.inl (Or.inr ⟨hy, hcr⟩)

private theorem rawY_cap_upper_in_upper_or_side (O : AnchoredOutput seed) (i : ℕ)
    {y : W U} (hy : y ∈ capAt O i (!(ySpec O i).lowerEnd) (rawY O i)) :
    y ∈ (ySpec O i).rawMarking.upper ∪ (ySpec O i).rawMarking.side := by
  by_cases hcr : y ∈ (ySpec O i).highBand.crop
  · right
    by_cases hn : 0 < cutIndex O i (ySpec O i).lowerCut
    · let j := (!(ySpec O i).lowerEnd, (ySpec O i).lowerCut)
      let B := chosenBox O i j hn
      let hC := (chosenClearance_spec O i j).2.2
      have hband : (ySpec O i).highBand =
          sideBandOfBox B hC false (fun _ hz hg hf => (ySpec O i).readLower _ hC hz hg hf) := by
        dsimp only [ChamberSpec.highBand]; rw [dite_eq_left hn]
      have hcr' : y ∈ B.localBox.region ∧ B.depths.cut y ∈ Ioo (-B.radius) B.radius := by
        rwa [hband] at hcr
      have hf_ge : 0 ≤ B.depths.cut y :=
        ((rawYQZ_read B.depths hC (B.source_within hcr'.1)).1.1 hy.1).2
      have hy_side : y ∈ (ySpec O i).highBand.mark.side := by
        rw [hband]; dsimp only [sideBandOfBox, productMarking]
        let K := ridgeAt O i j
        let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
        let l := bevelLine false B.radius
        let t : unitInterval := ⟨B.depths.cut y / B.radius,
          ⟨div_nonneg hf_ge B.radius_pos.le, (div_le_one B.radius_pos).2 hcr'.2.2.le⟩⟩
        let E := B.localBox.prodChart
        have hEy : E y = ((E y).1, l t) := Prod.ext rfl (Prod.ext (by
          change B.depths.cut y = (bevelLine false B.radius t).1
          dsimp [bevelLine, t]; field_simp [B.radius_pos.ne']; ring) (by
          change ridgeDepth O i j.1 y = (bevelLine false B.radius t).2; simpa [bevelLine] using hy.2))
        exact ⟨((E y).1, t), by change E.symm ((E y).1, l t) = y; rw [← hEy, E.left_inv hcr'.1]⟩
      exact Or.inr hy_side
    · have hem : (ySpec O i).highBand = emptySideBand O i _ false (ySpec O i).carrier := by
        dsimp only [ChamberSpec.highBand]; rw [dite_eq_right hn]
      rw [hem] at hcr; exact hcr.elim
  · exact Or.inl (Or.inr ⟨hy, hcr⟩)

private theorem squeezed_end_ridgeDepth (O : AnchoredOutput seed) (i : ℕ) (z : whole O i) :
    (z.val ∈ (canonicalWindows O).lowerEnd i →
      ridgeDepth O i (ySpec O i).lowerEnd (smoothTrack O i (1, z)) = 0) ∧
    (z.val ∈ (canonicalWindows O).upperEnd i →
      ridgeDepth O i (!(ySpec O i).lowerEnd) (smoothTrack O i (1, z)) = 0) := by
  have hb := squeezeScale_pos O i
  have hl := squeezeScale_le O i
  have hend := smoothSqueeze_endpoints hb hl
  have hlev := smoothTrack_finish_level O i z
  change (z.val ∈ (canonicalWindows O).lowerEnd i →
      ridgeDepth O i (yLowerEnd O i) (smoothTrack O i (1, z)) = 0) ∧
    (z.val ∈ (canonicalWindows O).upperEnd i →
      ridgeDepth O i (!(yLowerEnd O i)) (smoothTrack O i (1, z)) = 0)
  unfold yLowerEnd lowerSide Windows.lowerEnd Windows.upperEnd
  by_cases hp : (canonicalWindows O).first i % 2 = 1
  · simp only [hp, ite_true, decide_true, Bool.not_true]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      have hz1 : level U z.val = 1 := by rw [← hu]; rfl
      change 1 - squeezeScale O i / 2 - level U (smoothTrack O i (1, z)) = 0
      rw [hlev, hz1, hend.2]; ring
    · rintro ⟨p, hp0⟩
      have hz0 : level U z.val = 0 := by rw [← hp0]; rfl
      change level U (smoothTrack O i (1, z)) - squeezeScale O i / 2 = 0
      rw [hlev, hz0, hend.1]; ring
  · simp only [hp, ite_false]
    have hd : decide (H1.Handle.Side.bottom = H1.Handle.Side.top) = false := by decide
    rw [hd, Bool.not_false]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp0⟩
      have hz0 : level U z.val = 0 := by rw [← hp0]; rfl
      change level U (smoothTrack O i (1, z)) - squeezeScale O i / 2 = 0
      rw [hlev, hz0, hend.1]; ring
    · rintro ⟨u, hu⟩
      have hz1 : level U z.val = 1 := by rw [← hu]; rfl
      change 1 - squeezeScale O i / 2 - level U (smoothTrack O i (1, z)) = 0
      rw [hlev, hz1, hend.2]; ring

/-- Graded clause (a): `SlabFaceMapsR2` on `jointPushR2 O B X i` for every `O`, `B`, `X`, `i`. -/
theorem faceMaps_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)) := by
  let w := canonicalWindows O
  let L := jointLayoutR2 O B X
  let E := jointPushR2 O B X i
  have hfm : w.first i < w.middle i := ((canonical_selection O).1.2.2.1 i).1
  have hin : ∀ x : w.Y i, E.Ymap x ∈ (L.Yplus i).carrier := fun x => by
    rw [((a2_on_jointR2 O B X).2 i).1]; exact Or.inl (mem_range_self x)
  have hlow_in : w.Ylower i ⊆ w.Y i := B1X.rawLower_subset_Y hfm
  have hupp_in : w.Yupper i ⊆ w.Y i := B1X.rawUpper_subset_Y hfm
  refine ⟨
    { in_carrier := hin
      lower_in := hlow_in
      upper_in := hupp_in
      lowerRet := triadLowerRetraction (L.Yplus i)
      upperRet := triadUpperRetraction (L.Yplus i)
      lower_range := ?_
      upper_range := ?_ }⟩
  · intro x
    let z : whole O i := ⟨x.val, E.Y_in (hlow_in x.property)⟩
    let y : W U := smoothTrack O i (1, z)
    have hyY : y ∈ rawY O i := ⟨⟨x.val, hlow_in x.property⟩, rfl⟩
    have hE : E.Ymap ⟨x.val, hlow_in x.property⟩ = (rawMotionAt O i).finish y := rfl
    change E.Ymap ⟨x.val, hlow_in x.property⟩ ∈ (L.Yplus i).lower ∪ (L.Yplus i).side
    rw [hE]
    rcases x.property with ⟨_, hxe⟩ | hxf
    · rcases rawY_cap_lower_in_lower_or_side O i ⟨hyY, (squeezed_end_ridgeDepth O i z).1 hxe⟩ with hl | hs
      · exact Or.inl (Or.inl (mem_image_of_mem _ hl))
      · exact Or.inr (Or.inl (mem_image_of_mem _ hs))
    · have hyC : y ∈ rawCut O i .first := ⟨⟨x.val, hxf⟩, rfl⟩
      exact Or.inl (Or.inl (mem_image_of_mem _ (Or.inl hyC)))
  · intro x
    let z : whole O i := ⟨x.val, E.Y_in (hupp_in x.property)⟩
    let y : W U := smoothTrack O i (1, z)
    have hyY : y ∈ rawY O i := ⟨⟨x.val, hupp_in x.property⟩, rfl⟩
    have hE : E.Ymap ⟨x.val, hupp_in x.property⟩ = (rawMotionAt O i).finish y := rfl
    change E.Ymap ⟨x.val, hupp_in x.property⟩ ∈ (L.Yplus i).upper ∪ (L.Yplus i).side
    rw [hE]
    rcases x.property with ⟨_, hxe⟩ | hxf
    · rcases rawY_cap_upper_in_upper_or_side O i ⟨hyY, (squeezed_end_ridgeDepth O i z).2 hxe⟩ with hu | hs
      · exact Or.inl (Or.inl (mem_image_of_mem _ hu))
      · exact Or.inr (Or.inl (mem_image_of_mem _ hs))
    · have hyC : y ∈ rawCut O i .middle := ⟨⟨x.val, hxf⟩, rfl⟩
      exact Or.inl (Or.inl (mem_image_of_mem _ (Or.inl hyC)))

/-- Graded clause (d): exact B1 reduction on `jointLayoutR2 O B X`. -/
theorem b1_on_jointR2_of (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))
    (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))
    (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)) :
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I := by
  let I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i) := fun i => Classical.choice (hf i)
  exact ⟨I, (B1X.b1_iff_marked_groups I).2 fun i =>
    ⟨B1X.raw_Y_groups (canonical_selection O) i, hy i, hq i⟩⟩

end Context

/-! ## Part 2: Disjoint-triad `Pi1Data` decomposition and unconditional short-slab `Pi1Data` -/

private theorem pi1_map_id_apply {X : Type*} [TopologicalSpace X] (x : X)
    (a : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x a = a := by
  apply End.homEquiv.injective
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toArrow
  change (FundamentalGroupoid.map (ContinuousMap.id X)).map a.toArrow = a.toArrow
  rw [← hp]; rfl

private theorem clopen_joined_left {Y : Type*} [TopologicalSpace Y] {C D : Set Y}
    (hCO : IsOpen C) (hDO : IsOpen D) (hcov : ∀ y : Y, y ∈ C ∪ D) (hd : Disjoint C D)
    {u v : Y} (hu : u ∈ C) (hJ : Joined u v) :
    ∃ hv : v ∈ C, Joined (⟨u, hu⟩ : C) ⟨v, hv⟩ := by
  obtain ⟨γ⟩ := hJ
  have hsub : range γ ⊆ C :=
    (isPreconnected_range γ.continuous).subset_left_of_subset_union hCO hDO hd
      (fun _ ⟨t, ht⟩ => ht ▸ hcov (γ t)) ⟨u, ⟨0, γ.source⟩, hu⟩
  have hv : v ∈ C := γ.target ▸ hsub (mem_range_self 1)
  exact ⟨hv, ⟨{
    toFun := fun t => ⟨γ t, hsub (mem_range_self t)⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }⟩⟩

private theorem clopen_pi1_bijective {Y : Type*} [TopologicalSpace Y] {C D : Set Y}
    (hCO : IsOpen C) (hDO : IsOpen D) (hCC : IsClosed C) (hDC : IsClosed D)
    (hcov : ∀ y : Y, y ∈ C ∪ D) (hd : Disjoint C D) (c₀ : C) :
    Bijective (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ c₀) := by
  classical
  let j : C(C, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let rfun : Y → C := fun y => if hy : y ∈ C then ⟨y, hy⟩ else c₀
  have hrC : Continuous (C.restrict rfun) :=
    (continuous_subtype_val.subtype_mk _).congr fun y => (dif_pos y.property).symm
  have hrD : Continuous (D.restrict rfun) :=
    continuous_const.congr fun y => (dif_neg (fun hyC => disjoint_left.1 hd hyC y.property)).symm
  let r : C(Y, C) := ⟨rfun, continuous_of_closed_cover hCC hDC hcov hrC hrD⟩
  have hrj : r.comp j = ContinuousMap.id C := by
    ext x; change (if hy : x.val ∈ C then (⟨x.val, hy⟩ : C) else c₀).val = x.val
    rw [dif_pos x.property]
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h1 := congrArg (FundamentalGroup.map r (j c₀)) hab
    rw [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply, hrj, pi1_map_id_apply, pi1_map_id_apply] at h1
    exact h1
  · intro u
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective u.toArrow
    have hsub : range p ⊆ C :=
      (isPreconnected_range p.continuous).subset_left_of_subset_union hCO hDO hd
        (fun _ ⟨t, ht⟩ => ht ▸ hcov (p t)) ⟨c₀.val, ⟨0, p.source⟩, c₀.property⟩
    let q : Path c₀ c₀ := {
      toFun := fun t => ⟨p t, hsub (mem_range_self t)⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q), ?_⟩
    apply End.homEquiv.injective
    change Path.Homotopic.Quotient.mk (q.map j.continuous) = u.toArrow
    rw [← hp]; rfl

theorem pi1Iso_disjoint_union {X : Type} [TopologicalSpace X] {A₁ A₂ B₁ B₂ : Set X}
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hd : Disjoint B₁ B₂)
    (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) :
    Pi1Iso (A₁ ∪ A₂) (B₁ ∪ B₂) (union_subset (h₁.trans subset_union_left) (h₂.trans subset_union_right)) ↔
      Pi1Iso A₁ B₁ h₁ ∧ Pi1Iso A₂ B₂ h₂ := by
  let h := union_subset (h₁.trans subset_union_left) (h₂.trans subset_union_right)
  let S := ↥(A₁ ∪ A₂)
  let T := ↥(B₁ ∪ B₂)
  let CB₁ : Set T := {z | z.val ∈ B₁}
  let CB₂ : Set T := {z | z.val ∈ B₂}
  have hCB₁_eq : CB₁ = {z : T | z.val ∉ B₂} := by
    ext z; exact ⟨fun h1' h2' => disjoint_left.1 hd h1' h2', fun hn => z.property.resolve_right hn⟩
  have hCB₂_eq : CB₂ = {z : T | z.val ∉ B₁} := by
    ext z; exact ⟨fun h2' h1' => disjoint_left.1 hd h1' h2', fun hn => z.property.resolve_left hn⟩
  have hCB₁O : IsOpen CB₁ := hCB₁_eq ▸ hB₂.isOpen_compl.preimage continuous_subtype_val
  have hCB₂O : IsOpen CB₂ := hCB₂_eq ▸ hB₁.isOpen_compl.preimage continuous_subtype_val
  have hCB₁C : IsClosed CB₁ := hB₁.preimage continuous_subtype_val
  have hCB₂C : IsClosed CB₂ := hB₂.preimage continuous_subtype_val
  have hdB : Disjoint CB₁ CB₂ := disjoint_left.2 fun _ ha hb => disjoint_left.1 hd ha hb
  have hcovB : ∀ z : T, z ∈ CB₁ ∪ CB₂ := fun z => z.property
  let CA₁ : Set S := {z | z.val ∈ A₁}
  let CA₂ : Set S := {z | z.val ∈ A₂}
  have hCA₁_B : CA₁ = {z : S | z.val ∈ B₁} := by
    ext z; exact ⟨fun ha => h₁ ha, fun hb => z.property.resolve_right fun ha2 => disjoint_left.1 hd hb (h₂ ha2)⟩
  have hCA₂_B : CA₂ = {z : S | z.val ∈ B₂} := by
    ext z; exact ⟨fun ha => h₂ ha, fun hb => z.property.resolve_left fun ha1 => disjoint_left.1 hd (h₁ ha1) hb⟩
  have hCA₁_n : CA₁ = {z : S | z.val ∉ B₂} := by
    ext z; exact ⟨fun ha hb => disjoint_left.1 hd (h₁ ha) hb, fun hn => z.property.resolve_right fun ha2 => hn (h₂ ha2)⟩
  have hCA₂_n : CA₂ = {z : S | z.val ∉ B₁} := by
    ext z; exact ⟨fun ha hb => disjoint_left.1 hd hb (h₂ ha), fun hn => z.property.resolve_left fun ha1 => hn (h₁ ha1)⟩
  have hCA₁O : IsOpen CA₁ := hCA₁_n ▸ hB₂.isOpen_compl.preimage continuous_subtype_val
  have hCA₂O : IsOpen CA₂ := hCA₂_n ▸ hB₁.isOpen_compl.preimage continuous_subtype_val
  have hCA₁C : IsClosed CA₁ := hCA₁_B ▸ hB₁.preimage continuous_subtype_val
  have hCA₂C : IsClosed CA₂ := hCA₂_B ▸ hB₂.preimage continuous_subtype_val
  have hdA : Disjoint CA₁ CA₂ := disjoint_left.2 fun _ ha hb => disjoint_left.1 hd (h₁ ha) (h₂ hb)
  have hcovA : ∀ z : S, z ∈ CA₁ ∪ CA₂ := fun z => z.property
  let eA₁ : A₁ ≃ₜ CA₁ :=
    { toFun := fun x => ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eA₂ : A₂ ≃ₜ CA₂ :=
    { toFun := fun x => ⟨⟨x.val, Or.inr x.property⟩, x.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eB₁ : B₁ ≃ₜ CB₁ :=
    { toFun := fun x => ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eB₂ : B₂ ≃ₜ CB₂ :=
    { toFun := fun x => ⟨⟨x.val, Or.inr x.property⟩, x.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hequiv_bijective1 (x : A₁) :
      Bijective (FundamentalGroup.map (inc A₁ B₁ h₁) x) ↔
      Bijective (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) ⟨x.val, Or.inl x.property⟩) := by
    let jA : C(A₁, S) := ⟨fun a => ⟨a.val, Or.inl a.property⟩, continuous_subtype_val.subtype_mk _⟩
    let jB : C(B₁, T) := ⟨fun b => ⟨b.val, Or.inl b.property⟩, continuous_subtype_val.subtype_mk _⟩
    have hjA : Bijective (FundamentalGroup.map jA x) := by
      have h1' := clopen_pi1_bijective hCA₁O hCA₂O hCA₁C hCA₂C hcovA hdA (eA₁ x)
      have he : Bijective (FundamentalGroup.map ⟨eA₁, eA₁.continuous⟩ x) :=
        ⟨fun a b hab => by
          have hc := congrArg (FundamentalGroup.map ⟨eA₁.symm, eA₁.symm.continuous⟩ (eA₁ x)) hab
          rwa [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply,
            show (⟨eA₁.symm, eA₁.symm.continuous⟩ : C(CA₁, A₁)).comp ⟨eA₁, eA₁.continuous⟩ = ContinuousMap.id A₁
              from ContinuousMap.ext eA₁.left_inv, pi1_map_id_apply, pi1_map_id_apply] at hc,
         fun u => ⟨FundamentalGroup.map ⟨eA₁.symm, eA₁.symm.continuous⟩ (eA₁ x) u, by
          rw [← B1X.pi1_map_comp_apply,
            show (⟨eA₁, eA₁.continuous⟩ : C(A₁, CA₁)).comp ⟨eA₁.symm, eA₁.symm.continuous⟩ = ContinuousMap.id CA₁
              from ContinuousMap.ext eA₁.right_inv, pi1_map_id_apply]⟩⟩
      have hcomp : FundamentalGroup.map jA x =
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (eA₁ x)).comp
            (FundamentalGroup.map ⟨eA₁, eA₁.continuous⟩ x) :=
        funext fun a => B1X.pi1_map_comp_apply ⟨eA₁, eA₁.continuous⟩ ⟨Subtype.val, continuous_subtype_val⟩ x a
      rw [hcomp]; exact h1'.comp he
    have hjB : Bijective (FundamentalGroup.map jB (inc A₁ B₁ h₁ x)) := by
      have h1' := clopen_pi1_bijective hCB₁O hCB₂O hCB₁C hCB₂C hcovB hdB (eB₁ (inc A₁ B₁ h₁ x))
      have he : Bijective (FundamentalGroup.map ⟨eB₁, eB₁.continuous⟩ (inc A₁ B₁ h₁ x)) :=
        ⟨fun a b hab => by
          have hc := congrArg (FundamentalGroup.map ⟨eB₁.symm, eB₁.symm.continuous⟩ (eB₁ (inc A₁ B₁ h₁ x))) hab
          rwa [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply,
            show (⟨eB₁.symm, eB₁.symm.continuous⟩ : C(CB₁, B₁)).comp ⟨eB₁, eB₁.continuous⟩ = ContinuousMap.id B₁
              from ContinuousMap.ext eB₁.left_inv, pi1_map_id_apply, pi1_map_id_apply] at hc,
         fun u => ⟨FundamentalGroup.map ⟨eB₁.symm, eB₁.symm.continuous⟩ (eB₁ (inc A₁ B₁ h₁ x)) u, by
          rw [← B1X.pi1_map_comp_apply,
            show (⟨eB₁, eB₁.continuous⟩ : C(B₁, CB₁)).comp ⟨eB₁.symm, eB₁.symm.continuous⟩ = ContinuousMap.id CB₁
              from ContinuousMap.ext eB₁.right_inv, pi1_map_id_apply]⟩⟩
      have hcomp : FundamentalGroup.map jB (inc A₁ B₁ h₁ x) =
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (eB₁ (inc A₁ B₁ h₁ x))).comp
            (FundamentalGroup.map ⟨eB₁, eB₁.continuous⟩ (inc A₁ B₁ h₁ x)) :=
        funext fun a => B1X.pi1_map_comp_apply ⟨eB₁, eB₁.continuous⟩ ⟨Subtype.val, continuous_subtype_val⟩ _ a
      rw [hcomp]; exact h1'.comp he
    have hcomm : (FundamentalGroup.map jB (inc A₁ B₁ h₁ x)).comp (FundamentalGroup.map (inc A₁ B₁ h₁) x) =
        (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (jA x)).comp (FundamentalGroup.map jA x) := by
      ext a
      change FundamentalGroup.map jB (inc A₁ B₁ h₁ x) (FundamentalGroup.map (inc A₁ B₁ h₁) x a) =
        FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (jA x) (FundamentalGroup.map jA x a)
      rw [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply]; rfl
    exact ⟨fun hf => (Bijective.of_comp_iff' (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (jA x)) hjA).1
        (hcomm ▸ hjB.comp hf),
      fun hg => (hjB.of_comp_iff (FundamentalGroup.map (inc A₁ B₁ h₁) x)).1 (hcomm.symm ▸ hg.comp hjA)⟩
  have hequiv_bijective2 (x : A₂) :
      Bijective (FundamentalGroup.map (inc A₂ B₂ h₂) x) ↔
      Bijective (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) ⟨x.val, Or.inr x.property⟩) := by
    let jA : C(A₂, S) := ⟨fun a => ⟨a.val, Or.inr a.property⟩, continuous_subtype_val.subtype_mk _⟩
    let jB : C(B₂, T) := ⟨fun b => ⟨b.val, Or.inr b.property⟩, continuous_subtype_val.subtype_mk _⟩
    have hjA : Bijective (FundamentalGroup.map jA x) := by
      have h1' := clopen_pi1_bijective hCA₂O hCA₁O hCA₂C hCA₁C (fun z => (hcovA z).symm) hdA.symm (eA₂ x)
      have he : Bijective (FundamentalGroup.map ⟨eA₂, eA₂.continuous⟩ x) :=
        ⟨fun a b hab => by
          have hc := congrArg (FundamentalGroup.map ⟨eA₂.symm, eA₂.symm.continuous⟩ (eA₂ x)) hab
          rwa [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply,
            show (⟨eA₂.symm, eA₂.symm.continuous⟩ : C(CA₂, A₂)).comp ⟨eA₂, eA₂.continuous⟩ = ContinuousMap.id A₂
              from ContinuousMap.ext eA₂.left_inv, pi1_map_id_apply, pi1_map_id_apply] at hc,
         fun u => ⟨FundamentalGroup.map ⟨eA₂.symm, eA₂.symm.continuous⟩ (eA₂ x) u, by
          rw [← B1X.pi1_map_comp_apply,
            show (⟨eA₂, eA₂.continuous⟩ : C(A₂, CA₂)).comp ⟨eA₂.symm, eA₂.symm.continuous⟩ = ContinuousMap.id CA₂
              from ContinuousMap.ext eA₂.right_inv, pi1_map_id_apply]⟩⟩
      have hcomp : FundamentalGroup.map jA x =
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (eA₂ x)).comp
            (FundamentalGroup.map ⟨eA₂, eA₂.continuous⟩ x) :=
        funext fun a => B1X.pi1_map_comp_apply ⟨eA₂, eA₂.continuous⟩ ⟨Subtype.val, continuous_subtype_val⟩ x a
      rw [hcomp]; exact h1'.comp he
    have hjB : Bijective (FundamentalGroup.map jB (inc A₂ B₂ h₂ x)) := by
      have h1' := clopen_pi1_bijective hCB₂O hCB₁O hCB₂C hCB₁C (fun z => (hcovB z).symm) hdB.symm (eB₂ (inc A₂ B₂ h₂ x))
      have he : Bijective (FundamentalGroup.map ⟨eB₂, eB₂.continuous⟩ (inc A₂ B₂ h₂ x)) :=
        ⟨fun a b hab => by
          have hc := congrArg (FundamentalGroup.map ⟨eB₂.symm, eB₂.symm.continuous⟩ (eB₂ (inc A₂ B₂ h₂ x))) hab
          rwa [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply,
            show (⟨eB₂.symm, eB₂.symm.continuous⟩ : C(CB₂, B₂)).comp ⟨eB₂, eB₂.continuous⟩ = ContinuousMap.id B₂
              from ContinuousMap.ext eB₂.left_inv, pi1_map_id_apply, pi1_map_id_apply] at hc,
         fun u => ⟨FundamentalGroup.map ⟨eB₂.symm, eB₂.symm.continuous⟩ (eB₂ (inc A₂ B₂ h₂ x)) u, by
          rw [← B1X.pi1_map_comp_apply,
            show (⟨eB₂, eB₂.continuous⟩ : C(B₂, CB₂)).comp ⟨eB₂.symm, eB₂.symm.continuous⟩ = ContinuousMap.id CB₂
              from ContinuousMap.ext eB₂.right_inv, pi1_map_id_apply]⟩⟩
      have hcomp : FundamentalGroup.map jB (inc A₂ B₂ h₂ x) =
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (eB₂ (inc A₂ B₂ h₂ x))).comp
            (FundamentalGroup.map ⟨eB₂, eB₂.continuous⟩ (inc A₂ B₂ h₂ x)) :=
        funext fun a => B1X.pi1_map_comp_apply ⟨eB₂, eB₂.continuous⟩ ⟨Subtype.val, continuous_subtype_val⟩ _ a
      rw [hcomp]; exact h1'.comp he
    have hcomm : (FundamentalGroup.map jB (inc A₂ B₂ h₂ x)).comp (FundamentalGroup.map (inc A₂ B₂ h₂) x) =
        (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (jA x)).comp (FundamentalGroup.map jA x) := by
      ext a
      change FundamentalGroup.map jB (inc A₂ B₂ h₂ x) (FundamentalGroup.map (inc A₂ B₂ h₂) x a) =
        FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (jA x) (FundamentalGroup.map jA x a)
      rw [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply]; rfl
    exact ⟨fun hf => (Bijective.of_comp_iff' (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (jA x)) hjA).1
        (hcomm ▸ hjB.comp hf),
      fun hg => (hjB.of_comp_iff (FundamentalGroup.map (inc A₂ B₂ h₂) x)).1 (hcomm.symm ▸ hg.comp hjA)⟩
  constructor
  · rintro ⟨hsurj, hinj, hbij⟩
    refine ⟨⟨?_, ?_, fun x => (hequiv_bijective1 x).2 (hbij ⟨x.val, Or.inl x.property⟩)⟩,
            ⟨?_, ?_, fun x => (hequiv_bijective2 x).2 (hbij ⟨x.val, Or.inr x.property⟩)⟩⟩
    · intro y
      obtain ⟨x, hxJ⟩ := hsurj ⟨y.val, Or.inl y.property⟩
      obtain ⟨hx1, ⟨γ⟩⟩ := clopen_joined_left hCB₁O hCB₂O hcovB hdB y.property hxJ.symm
      have hxA1 : x.val ∈ A₁ := x.property.resolve_right fun ha2 => disjoint_left.1 hd hx1 (h₂ ha2)
      exact ⟨⟨x.val, hxA1⟩, (Joined.mk (γ.map eB₁.symm.continuous)).symm⟩
    · intro x y ⟨γ⟩
      have hJ : Joined (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h ⟨x.val, Or.inl x.property⟩)
          (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h ⟨y.val, Or.inl y.property⟩) :=
        ⟨γ.map (continuous_subtype_val.subtype_mk _)⟩
      obtain ⟨_, ⟨δ⟩⟩ := clopen_joined_left hCA₁O hCA₂O hcovA hdA x.property (hinj _ _ hJ)
      exact ⟨δ.map eA₁.symm.continuous⟩
    · intro y
      obtain ⟨x, hxJ⟩ := hsurj ⟨y.val, Or.inr y.property⟩
      obtain ⟨hx2, ⟨γ⟩⟩ := clopen_joined_left hCB₂O hCB₁O (fun z => (hcovB z).symm) hdB.symm y.property hxJ.symm
      have hxA2 : x.val ∈ A₂ := x.property.resolve_left fun ha1 => disjoint_left.1 hd (h₁ ha1) hx2
      exact ⟨⟨x.val, hxA2⟩, (Joined.mk (γ.map eB₂.symm.continuous)).symm⟩
    · intro x y ⟨γ⟩
      have hJ : Joined (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h ⟨x.val, Or.inr x.property⟩)
          (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h ⟨y.val, Or.inr y.property⟩) :=
        ⟨γ.map (continuous_subtype_val.subtype_mk _)⟩
      obtain ⟨_, ⟨δ⟩⟩ := clopen_joined_left hCA₂O hCA₁O (fun z => (hcovA z).symm) hdA.symm x.property (hinj _ _ hJ)
      exact ⟨δ.map eA₂.symm.continuous⟩
  · rintro ⟨⟨hs1, hi1, hb1⟩, ⟨hs2, hi2, hb2⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y
      rcases y.property with hy1 | hy2
      · obtain ⟨x, ⟨γ⟩⟩ := hs1 ⟨y.val, hy1⟩
        exact ⟨⟨x.val, Or.inl x.property⟩, ⟨γ.map (continuous_subtype_val.subtype_mk _)⟩⟩
      · obtain ⟨x, ⟨γ⟩⟩ := hs2 ⟨y.val, hy2⟩
        exact ⟨⟨x.val, Or.inr x.property⟩, ⟨γ.map (continuous_subtype_val.subtype_mk _)⟩⟩
    · intro x y hJ
      rcases x.property with hx1 | hx2
      · obtain ⟨hyB1, ⟨γ⟩⟩ := clopen_joined_left hCB₁O hCB₂O hcovB hdB (h₁ hx1) hJ
        have hy1 : y.val ∈ A₁ := y.property.resolve_right fun ha2 => disjoint_left.1 hd hyB1 (h₂ ha2)
        obtain ⟨δ⟩ := hi1 ⟨x.val, hx1⟩ ⟨y.val, hy1⟩ ⟨γ.map eB₁.symm.continuous⟩
        exact ⟨δ.map (continuous_subtype_val.subtype_mk _)⟩
      · obtain ⟨hyB2, ⟨γ⟩⟩ := clopen_joined_left hCB₂O hCB₁O (fun z => (hcovB z).symm) hdB.symm (h₂ hx2) hJ
        have hy2 : y.val ∈ A₂ := y.property.resolve_left fun ha1 => disjoint_left.1 hd (h₁ ha1) hyB2
        obtain ⟨δ⟩ := hi2 ⟨x.val, hx2⟩ ⟨y.val, hy2⟩ ⟨γ.map eB₂.symm.continuous⟩
        exact ⟨δ.map (continuous_subtype_val.subtype_mk _)⟩
    · intro x
      rcases x.property with hx1 | hx2
      · exact (hequiv_bijective1 ⟨x.val, hx1⟩).1 (hb1 ⟨x.val, hx1⟩)
      · exact (hequiv_bijective2 ⟨x.val, hx2⟩).1 (hb2 ⟨x.val, hx2⟩)

section TriadPi1
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem pi1Data_disjointTriadUnion (A B : RelTriad U) (hd : Disjoint A.carrier B.carrier) :
    Pi1Data (disjointTriadUnion A B hd) ↔ Pi1Data A ∧ Pi1Data B := by
  constructor
  · intro h
    have hl := (pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.lower_in B.lower_in).1 h.lower
    have hu := (pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.upper_in B.upper_in).1 h.upper
    exact ⟨B1X.pi1Data_of_face_isos hl.1 hu.1, B1X.pi1Data_of_face_isos hl.2 hu.2⟩
  · rintro ⟨hA, hB⟩
    exact B1X.pi1Data_of_face_isos
      ((pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.lower_in B.lower_in).2 ⟨hA.lower, hB.lower⟩)
      ((pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.upper_in B.upper_in).2 ⟨hA.upper, hB.upper⟩)

private theorem pi1Data_of_eq {A B : RelTriad U}
    (hC : A.carrier = B.carrier) (hL : A.lower = B.lower) (hU : A.upper = B.upper)
    (hA : Pi1Data A) : Pi1Data B := by
  refine B1X.pi1Data_of_face_isos ?_ ?_
  · cases A; cases B; dsimp only at hC hL; subst hC; subst hL; exact hA.lower
  · cases A; cases B; dsimp only at hC hU; subst hC; subst hU; exact hA.upper

private theorem pi1Iso_of_simplyConnected {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B)
    (hA_ne : Nonempty A) (hA_pc : PathConnectedSpace A) (hB_pc : PathConnectedSpace B)
    (hA_sc : ∀ x : A, Subsingleton (FundamentalGroup A x))
    (hB_sc : ∀ y : B, Subsingleton (FundamentalGroup B y)) :
    Pi1Iso A B h := by
  obtain ⟨a₀⟩ := hA_ne
  refine ⟨fun y => ⟨a₀, PathConnectedSpace.joined _ _⟩, fun x y _ => PathConnectedSpace.joined x y, fun x => ?_⟩
  letI := hA_sc x
  letI := hB_sc (inc A B h x)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨1, Subsingleton.elim _ _⟩⟩

private theorem ballSlab_pi1Data (O : AnchoredOutput seed) (i : ℕ)
    (B : H2L.CoordinateFootprint (P ⊕ U)) : Pi1Data (ballSlab O i B) := by
  let b0 : Ball4 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let t0 : unitInterval := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let : ContractibleSpace Ball4 := (convex_closedBall (0 : Euclidean4) 1).contractibleSpace b0
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace t0
  have hB4_thin : ∀ x y : Ball4, Subsingleton (Path.Homotopic.Quotient x y) := fun _ _ => inferInstance
  have hI_thin : ∀ x y : unitInterval, Subsingleton (Path.Homotopic.Quotient x y) := fun _ _ => inferInstance
  have hCyl_thin : ∀ x y : BallCyl, Subsingleton (Path.Homotopic.Quotient x y) := fun x y => by
    constructor; intro p q
    rw [← Path.Homotopic.prod_projLeft_projRight p, ← Path.Homotopic.prod_projLeft_projRight q]
    exact congrArg₂ Path.Homotopic.prod ((hB4_thin x.1 y.1).elim _ _) ((hI_thin x.2 y.2).elim _ _)
  let eC := ballSlabHomeo O i B
  have hCar_pc : PathConnectedSpace (ballSlab O i B).carrier := eC.surjective.pathConnectedSpace eC.continuous
  have hCar_sc : ∀ y : (ballSlab O i B).carrier, Subsingleton (FundamentalGroup (ballSlab O i B).carrier y) := fun y => by
    have := B1X.thin_paths_of_retract ⟨eC.symm, eC.symm.continuous⟩ ⟨eC, eC.continuous⟩ eC.apply_symm_apply hCyl_thin y y
    exact End.homEquiv.injective.subsingleton
  have slice_iso (a₀ : WidthTwo) (hsub : (boundaryCollar U).map '' (B.carrier ×ˢ {a₀}) ⊆ (ballSlab O i B).carrier) :
      Pi1Iso ((boundaryCollar U).map '' (B.carrier ×ˢ {a₀})) (ballSlab O i B).carrier hsub := by
    let F := (boundaryCollar U).map '' (B.carrier ×ˢ {a₀})
    let f : C(Ball4, F) :=
      ⟨fun u => ⟨(boundaryCollar U).map ((ballToBaseHomeo B u).val, a₀),
        ⟨((ballToBaseHomeo B u).val, a₀), ⟨(ballToBaseHomeo B u).property, rfl⟩, rfl⟩⟩,
       ((boundaryCollar U).map.continuous.comp
         ((continuous_subtype_val.comp (ballToBaseHomeo B).continuous).prodMk continuous_const)).subtype_mk _⟩
    have hf_surj : Surjective f := by
      rintro ⟨_, ⟨⟨p, a⟩, ⟨hp, rfl⟩, rfl⟩⟩
      refine ⟨(ballToBaseHomeo B).symm ⟨p, hp⟩, Subtype.ext ?_⟩
      change (boundaryCollar U).map ((ballToBaseHomeo B ((ballToBaseHomeo B).symm ⟨p, hp⟩)).val, a) = _
      rw [(ballToBaseHomeo B).apply_symm_apply]
    have hf_inj : Injective f := fun u v huv => by
      have h1 := (boundaryCollar U).embedding.injective (congrArg Subtype.val huv)
      exact (ballToBaseHomeo B).injective (Subtype.ext (congrArg Prod.fst h1))
    let eF : Ball4 ≃ₜ F := (f.continuous.isClosedEmbedding hf_inj).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hf_surj.range_eq)
    have hF_pc : PathConnectedSpace F := eF.surjective.pathConnectedSpace eF.continuous
    have hF_sc : ∀ x : F, Subsingleton (FundamentalGroup F x) := fun x => by
      have := B1X.thin_paths_of_retract ⟨eF.symm, eF.symm.continuous⟩ ⟨eF, eF.continuous⟩ eF.apply_symm_apply hB4_thin x x
      exact End.homEquiv.injective.subsingleton
    exact pi1Iso_of_simplyConnected hsub ⟨eF b0⟩ hF_pc hCar_pc hF_sc hCar_sc
  exact B1X.pi1Data_of_face_isos (slice_iso collarZero (ballSlab O i B).lower_in)
    (slice_iso (shortDepth O i) (ballSlab O i B).upper_in)

theorem slabTriadR2_pi1Data (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    Pi1Data (slabTriadOf (designedFitR2 O) i j) := by
  let F := designedFitR2 O i
  have single (B : H2L.CoordinateFootprint (P ⊕ U)) (hEq : baseOf (designedFitR2 O) i j = B.carrier) :
      Pi1Data (slabTriadOf (designedFitR2 O) i j) :=
    pi1Data_of_eq (by simp [ballSlab, slabTriadOf, footprintTriad, hEq])
      (by simp [ballSlab, slabTriadOf, footprintTriad, hEq])
      (by simp [ballSlab, slabTriadOf, footprintTriad, hEq]) (ballSlab_pi1Data O i B)
  cases j with
  | yToward => exact single F.upperY F.yt_eq
  | qAway => exact single F.upperQAway F.qa_eq
  | qToward => exact single F.upperQToward F.qt_eq
  | yAway =>
    by_cases hi : i = 0
    · subst hi
      exact pi1Data_of_eq
        (by change (ballSlab O 0 F.bottomResident).carrier = _; simp [ballSlab, slabTriadOf, footprintTriad]; change _ = F.yAway ×ˢ _; rw [F.bottom_eq, designedFitR2_zero_no_extra O]; simp)
        (by change (ballSlab O 0 F.bottomResident).lower = _; simp [ballSlab, slabTriadOf, footprintTriad]; change _ = F.yAway ×ˢ _; rw [F.bottom_eq, designedFitR2_zero_no_extra O]; simp)
        (by change (ballSlab O 0 F.bottomResident).upper = _; simp [ballSlab, slabTriadOf, footprintTriad]; change _ = F.yAway ×ˢ _; rw [F.bottom_eq, designedFitR2_zero_no_extra O]; simp)
        (ballSlab_pi1Data O 0 F.bottomResident)
    · obtain ⟨E, hE, hdB⟩ := fit_positive_away_clearance O F
        (joint_first_pos_of_index_pos O (Nat.pos_of_ne_zero hi))
      have hEq : baseOf (designedFitR2 O) i .yAway = F.bottomResident.carrier ∪ E.carrier := by
        change F.yAway = _; rw [F.bottom_eq, hE]; rfl
      have hdC : Disjoint (ballSlab O i F.bottomResident).carrier (ballSlab O i E).carrier := by
        apply disjoint_left.2
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
        exact disjoint_left.1 hdB hp.1 (((boundaryCollar U).embedding.injective hqp) ▸ hq.1)
      have hU_pi1 : Pi1Data (disjointTriadUnion (ballSlab O i F.bottomResident) (ballSlab O i E) hdC) :=
        (pi1Data_disjointTriadUnion _ _ hdC).2 ⟨ballSlab_pi1Data O i F.bottomResident, ballSlab_pi1Data O i E⟩
      exact pi1Data_of_eq
        (by change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
            rw [← image_union, ← union_prod, hEq])
        (by change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
            rw [← image_union, ← union_prod, hEq])
        (by change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
            rw [← image_union, ← union_prod, hEq]) hU_pi1

theorem ySlabMarksR2_pi1Data (O : AnchoredOutput seed) (i : ℕ) :
    Pi1Data (ySlabMarksOf (designedFitR2 O) i) :=
  (pi1Data_disjointTriadUnion _ _ _).2 ⟨slabTriadR2_pi1Data O i .yAway, slabTriadR2_pi1Data O i .yToward⟩

theorem qSlabMarksR2_pi1Data (O : AnchoredOutput seed) (i : ℕ) :
    Pi1Data (qSlabMarksOf (designedFitR2 O) i) :=
  (pi1Data_disjointTriadUnion _ _ _).2 ⟨slabTriadR2_pi1Data O i .qAway, slabTriadR2_pi1Data O i .qToward⟩

theorem yplus_pi1Data_iff_chamber (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Pi1Data ((jointLayoutR2 O B X).Yplus i) ↔ Pi1Data (yChamber O i) :=
  (pi1Data_disjointTriadUnion (yChamber O i) (ySlabMarksOf (designedFitR2 O) i) _).trans
    (and_iff_left (ySlabMarksR2_pi1Data O i))

theorem qplus_pi1Data_iff_chamber (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Pi1Data ((jointLayoutR2 O B X).Qplus i) ↔ Pi1Data (qChamber O i) :=
  (pi1Data_disjointTriadUnion (qChamber O i) (qSlabMarksOf (designedFitR2 O) i) _).trans
    (and_iff_left (qSlabMarksR2_pi1Data O i))

end TriadPi1

end Poincare4D.H2N

section SignatureChecks
open TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton Poincare4D.OriginalCountableMorseDecomposition Poincare4D.ProperCobordism
open Poincare4D.H2F Poincare4D.B2S Poincare4D.H2N

example : ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
    letI := CappedBoundary.cappedChartedSpace (U := (U : Set P))
    letI := CappedBoundary.isManifold_capped (U := (U : Set P))
    letI := TopologicalSpace.Opens.instChartedSpace (X := P)
    Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)) :=
  @Poincare4D.H2N.faceMaps_on_jointR2

example : ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hf : letI := CappedBoundary.cappedChartedSpace (U := (U : Set P))
          letI := CappedBoundary.isManifold_capped (U := (U : Set P))
          letI := TopologicalSpace.Opens.instChartedSpace (X := P)
          ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))
    (hy : letI := CappedBoundary.cappedChartedSpace (U := (U : Set P))
          letI := CappedBoundary.isManifold_capped (U := (U : Set P))
          letI := TopologicalSpace.Opens.instChartedSpace (X := P)
          ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))
    (hq : letI := CappedBoundary.cappedChartedSpace (U := (U : Set P))
          letI := CappedBoundary.isManifold_capped (U := (U : Set P))
          letI := TopologicalSpace.Opens.instChartedSpace (X := P)
          ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)),
    letI := CappedBoundary.cappedChartedSpace (U := (U : Set P))
    letI := CappedBoundary.isManifold_capped (U := (U : Set P))
    letI := TopologicalSpace.Opens.instChartedSpace (X := P)
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I :=
  @Poincare4D.H2N.b1_on_jointR2_of
end SignatureChecks
