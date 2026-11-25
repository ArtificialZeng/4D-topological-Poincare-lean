import H2NA3R2
import B1XGroups
import B1XRawGroups

/-! Graded clauses (a) and (d) on the canonical layout R2 (`jointLayoutR2 O B X`):
universal `RelTriad` corner retractions, `faceMaps_on_jointR2` for every index `i`
(including `0`), and the exact reduction `b1_on_jointR2_of`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X DifferentialGeometry.Topology

theorem continuous_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ x, x ∈ A ∪ B)
    {f : X → Y} (cfA : Continuous (A.domRestrict f)) (cfB : Continuous (B.domRestrict f)) :
    Continuous f := by
  rw [continuous_iff_isClosed]; intro K hK
  have h1 : f ⁻¹' K = Subtype.val '' (A.domRestrict f ⁻¹' K) ∪ Subtype.val '' (B.domRestrict f ⁻¹' K) := by
    ext x; constructor
    · intro hx; exact (hAB x).elim (fun ha => Or.inl ⟨⟨x, ha⟩, hx, rfl⟩) (fun hb => Or.inr ⟨⟨x, hb⟩, hx, rfl⟩)
    · rintro (⟨⟨_, _⟩, hx, rfl⟩ | ⟨⟨_, _⟩, hx, rfl⟩) <;> exact hx
  rw [h1]
  exact (hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage cfA)).union
    (hB.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage cfB))

private def segToEnd (e₀ : unitInterval) : C(unitInterval × unitInterval, unitInterval) where
  toFun q := ⟨(1 - (q.1 : ℝ)) * (e₀ : ℝ) + (q.1 : ℝ) * (q.2 : ℝ),
    ⟨add_nonneg (mul_nonneg (sub_nonneg.2 q.1.property.2) e₀.property.1)
        (mul_nonneg q.1.property.1 q.2.property.1),
     by nlinarith [q.1.property.1, q.1.property.2, e₀.property.2, q.2.property.2]⟩⟩
  continuous_toFun := Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))) _

private theorem segToEnd_zero (e₀ s : unitInterval) : segToEnd e₀ (0, s) = e₀ :=
  Subtype.ext (by change (1 - (0 : ℝ)) * (e₀ : ℝ) + (0 : ℝ) * (s : ℝ) = (e₀ : ℝ); ring)
private theorem segToEnd_one (e₀ s : unitInterval) : segToEnd e₀ (1, s) = s :=
  Subtype.ext (by change (1 - (1 : ℝ)) * (e₀ : ℝ) + (1 : ℝ) * (s : ℝ) = (s : ℝ); ring)
private theorem segToEnd_self (e₀ t : unitInterval) : segToEnd e₀ (t, e₀) = e₀ :=
  Subtype.ext (by change (1 - (t : ℝ)) * (e₀ : ℝ) + (t : ℝ) * (e₀ : ℝ) = (e₀ : ℝ); ring)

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
    · rw [dite_eq_left hs]; apply Subtype.ext
      change (Z.side_chart.symm ((Z.side_chart ⟨q.2.val.val, hs⟩).1,
        segToEnd e₀ (q.1, (Z.side_chart ⟨q.2.val.val, hs⟩).2))).val = q.2.val.val
      rw [(hside_end ⟨q.2.val.val, hs⟩).1 hf, segToEnd_self, ← (hside_end ⟨q.2.val.val, hs⟩).1 hf,
        Prod.mk.eta, Z.side_chart.symm_apply_apply]
    · exact dite_eq_right hs
  let AF : Set (unitInterval × R) := {q | q.2.val.val ∈ F}
  let AS : Set (unitInterval × R) := {q | q.2.val.val ∈ Z.side}
  have hAF : IsClosed AF := hF_comp.isClosed.preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hAS : IsClosed AS := Z.side_compact.isClosed.preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcontF : Continuous (AF.domRestrict Hfun) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).congr fun q =>
      (hHF q.val q.property).symm
  have hcontS : Continuous (AS.domRestrict Hfun) := by
    have hc : Continuous (fun q : AS => sideMove (q.val.1, ⟨q.val.2.val.val, q.property⟩)) :=
      sideMove.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    exact hc.congr fun q => by
      have hq : q.val.2.val.val ∈ Z.side := q.property
      change sideMove (q.val.1, ⟨q.val.2.val.val, hq⟩) = Hfun q.val
      dsimp only [Hfun]; rw [dite_eq_left hq]
  let Hmap : C(unitInterval × R, Z.carrier) :=
    ⟨Hfun, continuous_of_closed_cover hAF hAS (fun q => q.2.property) hcontF hcontS⟩
  have hzero_mem : ∀ x : R, (Hmap (0, x)).val ∈ F := fun x => by
    change (Hfun (0, x)).val ∈ F; dsimp only [Hfun]
    by_cases hs : x.val.val ∈ Z.side
    · rw [dite_eq_left hs]
      let w := Z.side_chart.symm ((Z.side_chart ⟨x.val.val, hs⟩).1, segToEnd e₀ (0, (Z.side_chart ⟨x.val.val, hs⟩).2))
      refine (hside_end w).2 ?_
      change (Z.side_chart (Z.side_chart.symm _)).2 = e₀
      rw [Z.side_chart.apply_symm_apply, segToEnd_zero]
    · rw [dite_eq_right hs]; exact x.property.resolve_right hs
  let ret : C(R, F) :=
    ⟨fun x => ⟨(Hmap (0, x)).val, hzero_mem x⟩,
     (continuous_subtype_val.comp (Hmap.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine
    { region := R
      contains := fun a _ => Or.inl a.property
      retract := ret
      fixes := fun a => Subtype.ext (congrArg (fun v : Z.carrier => v.val)
        (hHF (0, ⟨inc F Z.carrier hF_in a, Or.inl a.property⟩) a.property))
      deform :=
        { toFun := Hmap
          map_zero_left := fun _ => Subtype.ext rfl
          map_one_left := fun x => by
            change Hfun (1, x) = x.val; dsimp only [Hfun]
            by_cases hs : x.val.val ∈ Z.side
            · rw [dite_eq_left hs]; apply Subtype.ext
              change (Z.side_chart.symm ((Z.side_chart ⟨x.val.val, hs⟩).1,
                segToEnd e₀ (1, (Z.side_chart ⟨x.val.val, hs⟩).2))).val = x.val.val
              rw [segToEnd_one, Prod.mk.eta, Z.side_chart.symm_apply_apply]
            · exact dite_eq_right hs } }

def triadLowerRetraction (Z : RelTriad U) : CornerRetractionR2 Z Z.lower Z.lower_in :=
  triadEndRetraction Z Z.lower Z.lower_in Z.lower_compact 0 Z.side_lower
def triadUpperRetraction (Z : RelTriad U) : CornerRetractionR2 Z Z.upper Z.upper_in :=
  triadEndRetraction Z Z.upper Z.upper_in Z.upper_compact 1 Z.side_upper

private theorem rawY_cap_lower_in_lower_or_side (O : AnchoredOutput seed) (i : ℕ)
    {y : W U} (hy : y ∈ capAt O i (ySpec O i).lowerEnd (rawY O i)) :
    y ∈ (ySpec O i).rawMarking.lower ∪ (ySpec O i).rawMarking.side := by
  by_cases hcr : y ∈ (ySpec O i).lowBand.crop
  · right; have hn := ySpec_upperCut_pos O i
    let j := ((ySpec O i).lowerEnd, (ySpec O i).upperCut)
    let B := chosenBox O i j hn; let hC := (chosenClearance_spec O i j).2.2
    have hband : (ySpec O i).lowBand =
        sideBandOfBox B hC true (fun _ hz hg hf => (ySpec O i).readUpper _ hC hz hg hf) := by
      dsimp only [ChamberSpec.lowBand]; rw [dite_eq_left hn]
    have hcr' : y ∈ B.localBox.region ∧ B.depths.cut y ∈ Ioo (-B.radius) B.radius := by rwa [hband] at hcr
    have hf_le : B.depths.cut y ≤ 0 := ((rawYQZ_read B.depths hC (B.source_within hcr'.1)).1.1 hy.1).2
    have hy_side : y ∈ (ySpec O i).lowBand.mark.side := by
      rw [hband]; dsimp only [sideBandOfBox, productMarking]
      let K := ridgeAt O i j; let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
      let l := bevelLine true B.radius
      let t : unitInterval := ⟨1 + B.depths.cut y / B.radius,
        ⟨by have hdiv := div_le_div_of_nonneg_right hcr'.2.1.le B.radius_pos.le
            rw [neg_div, div_self B.radius_pos.ne'] at hdiv; linarith,
         by have := div_nonpos_of_nonpos_of_nonneg hf_le B.radius_pos.le; linarith⟩⟩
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
  · right; by_cases hn : 0 < cutIndex O i (ySpec O i).lowerCut
    · let j := (!(ySpec O i).lowerEnd, (ySpec O i).lowerCut)
      let B := chosenBox O i j hn; let hC := (chosenClearance_spec O i j).2.2
      have hband : (ySpec O i).highBand =
          sideBandOfBox B hC false (fun _ hz hg hf => (ySpec O i).readLower _ hC hz hg hf) := by
        dsimp only [ChamberSpec.highBand]; rw [dite_eq_left hn]
      have hcr' : y ∈ B.localBox.region ∧ B.depths.cut y ∈ Ioo (-B.radius) B.radius := by rwa [hband] at hcr
      have hf_ge : 0 ≤ B.depths.cut y := ((rawYQZ_read B.depths hC (B.source_within hcr'.1)).1.1 hy.1).2
      have hy_side : y ∈ (ySpec O i).highBand.mark.side := by
        rw [hband]; dsimp only [sideBandOfBox, productMarking]
        let K := ridgeAt O i j; let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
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
  have hend := smoothSqueeze_endpoints (squeezeScale_pos O i) (squeezeScale_le O i)
  have hlev := smoothTrack_finish_level O i z
  change (z.val ∈ (canonicalWindows O).lowerEnd i → ridgeDepth O i (yLowerEnd O i) (smoothTrack O i (1, z)) = 0) ∧
    (z.val ∈ (canonicalWindows O).upperEnd i → ridgeDepth O i (!(yLowerEnd O i)) (smoothTrack O i (1, z)) = 0)
  unfold yLowerEnd lowerSide Windows.lowerEnd Windows.upperEnd
  by_cases hp : (canonicalWindows O).first i % 2 = 1
  · simp only [hp, ite_true, decide_true, Bool.not_true]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩; have hz1 : level U z.val = 1 := by rw [← hu]; rfl
      change 1 - squeezeScale O i / 2 - level U (smoothTrack O i (1, z)) = 0; rw [hlev, hz1, hend.2]; ring
    · rintro ⟨p, hp0⟩; have hz0 : level U z.val = 0 := by rw [← hp0]; rfl
      change level U (smoothTrack O i (1, z)) - squeezeScale O i / 2 = 0; rw [hlev, hz0, hend.1]; ring
  · simp only [hp, ite_false]
    rw [show decide (H1.Handle.Side.bottom = H1.Handle.Side.top) = false by decide, Bool.not_false]; refine ⟨?_, ?_⟩
    · rintro ⟨p, hp0⟩; have hz0 : level U z.val = 0 := by rw [← hp0]; rfl
      change level U (smoothTrack O i (1, z)) - squeezeScale O i / 2 = 0; rw [hlev, hz0, hend.1]; ring
    · rintro ⟨u, hu⟩; have hz1 : level U z.val = 1 := by rw [← hu]; rfl
      change 1 - squeezeScale O i / 2 - level U (smoothTrack O i (1, z)) = 0; rw [hlev, hz1, hend.2]; ring

/-- Graded clause (a): `SlabFaceMapsR2` on `jointPushR2 O B X i` for every `O`, `B`, `X`, `i`. -/
theorem faceMaps_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)) := by
  let w := canonicalWindows O; let L := jointLayoutR2 O B X; let E := jointPushR2 O B X i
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
    change (rawMotionAt O i).finish y ∈ (L.Yplus i).lower ∪ (L.Yplus i).side
    rcases x.property with ⟨_, hxe⟩ | hxf
    · rcases rawY_cap_lower_in_lower_or_side O i ⟨hyY, (squeezed_end_ridgeDepth O i z).1 hxe⟩ with hl | hs
      · exact Or.inl (Or.inl (mem_image_of_mem _ hl))
      · exact Or.inr (Or.inl (mem_image_of_mem _ hs))
    · exact Or.inl (Or.inl (mem_image_of_mem _ (Or.inl ⟨⟨x.val, hxf⟩, rfl⟩)))
  · intro x
    let z : whole O i := ⟨x.val, E.Y_in (hupp_in x.property)⟩
    let y : W U := smoothTrack O i (1, z)
    have hyY : y ∈ rawY O i := ⟨⟨x.val, hupp_in x.property⟩, rfl⟩
    change (rawMotionAt O i).finish y ∈ (L.Yplus i).upper ∪ (L.Yplus i).side
    rcases x.property with ⟨_, hxe⟩ | hxf
    · rcases rawY_cap_upper_in_upper_or_side O i ⟨hyY, (squeezed_end_ridgeDepth O i z).2 hxe⟩ with hu | hs
      · exact Or.inl (Or.inl (mem_image_of_mem _ hu))
      · exact Or.inr (Or.inl (mem_image_of_mem _ hs))
    · exact Or.inl (Or.inl (mem_image_of_mem _ (Or.inl ⟨⟨x.val, hxf⟩, rfl⟩)))

/-- Graded clause (d): exact B1 reduction on `jointLayoutR2 O B X`. -/
theorem b1_on_jointR2_of (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))
    (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))
    (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)) :
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I := by
  let I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i) := fun i => Classical.choice (hf i)
  exact ⟨I, (B1X.b1_iff_marked_groups I).2 fun i =>
    ⟨B1X.raw_Y_groups (canonical_selection O) i, hy i, hq i⟩⟩

end Poincare4D.H2N
