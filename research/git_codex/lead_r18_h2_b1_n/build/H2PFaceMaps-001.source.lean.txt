import H2PCornerRetract
import B1XGroups

/-! Graded clause (a): unconditional `SlabFaceMapsR2 (jointPushR2 O B X i)`
for every `O`, `B`, `X`, and every `i : ℕ` (including `0`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem chamber_lowerFace_iff_lowBand {O : AnchoredOutput seed} {i : ℕ}
    (S : ChamberSpec O i) (x : S.lowBand.mark.side) :
    x.val ∈ S.lowerFace ↔ (S.lowBand.mark.side_chart x).2 = 0 := by
  have hxC : x.val ∈ S.lowBand.mark.carrier := S.lowBand.side_eq ▸ x.property
  have hcap : x.val ∈ capAt O i S.lowerEnd S.carrier := S.lowBand.carrier_in hxC
  have hcut : x.val ∉ rawCut O i S.lowerCut := otherCut_off_germ O i S.cut_ne (S.lowBand.carrier_zone hxC)
  have h1 : x.val ∈ S.lowerFace ↔ x.val ∉ S.lowBand.crop := by
    simp [ChamberSpec.lowerFace, hcap, hcut]
  exact h1.trans ((S.lowBand.cap_end x.val hxC).trans (S.lowBand.mark.side_lower x))

private theorem chamber_upperFace_iff_highBand {O : AnchoredOutput seed} {i : ℕ}
    (S : ChamberSpec O i) (x : S.highBand.mark.side) :
    x.val ∈ S.upperFace ↔ (S.highBand.mark.side_chart x).2 = 1 := by
  have hxC : x.val ∈ S.highBand.mark.carrier := S.highBand.side_eq ▸ x.property
  have hcap : x.val ∈ capAt O i (!S.lowerEnd) S.carrier := S.highBand.carrier_in hxC
  have hcut : x.val ∉ rawCut O i S.upperCut := otherCut_off_germ O i S.cut_ne.symm (S.highBand.carrier_zone hxC)
  have h1 : x.val ∈ S.upperFace ↔ x.val ∉ S.highBand.crop := by
    simp [ChamberSpec.upperFace, hcap, hcut]
  exact h1.trans ((S.highBand.cap_end x.val hxC).trans (S.highBand.mark.side_upper x))

private theorem smoothTrack_on_lowerEnd (O : AnchoredOutput seed) (i : ℕ)
    {x : W U} (hxW : x ∈ whole O i) (hxE : x ∈ (canonicalWindows O).lowerEnd i) :
    ridgeDepth O i (yLowerEnd O i) (smoothTrack O i (1, ⟨x, hxW⟩)) = 0 := by
  have hb := squeezeScale_pos O i
  have hl := squeezeScale_le O i
  have hlev : level U (smoothTrack O i (1, ⟨x, hxW⟩)) = smoothSqueeze (squeezeScale O i) (level U x) :=
    smoothTrack_finish_level O i ⟨x, hxW⟩
  rw [← lowerSide_eq] at hxE
  unfold yLowerEnd
  cases hs : lowerSide (canonicalWindows O) i with
  | bottom =>
    rw [hs] at hxE; obtain ⟨p, hp⟩ := hxE
    have h0 : level U x = 0 := by rw [← hp]; rfl
    change level U (smoothTrack O i (1, ⟨x, hxW⟩)) - squeezeScale O i / 2 = 0
    rw [hlev, h0, (smoothSqueeze_endpoints hb hl).1, sub_self]
  | top =>
    rw [hs] at hxE; obtain ⟨u, hu⟩ := hxE
    have h1 : level U x = 1 := by rw [← hu]; rfl
    change 1 - squeezeScale O i / 2 - level U (smoothTrack O i (1, ⟨x, hxW⟩)) = 0
    rw [hlev, h1, (smoothSqueeze_endpoints hb hl).2, sub_self]

private theorem smoothTrack_on_upperEnd (O : AnchoredOutput seed) (i : ℕ)
    {x : W U} (hxW : x ∈ whole O i) (hxE : x ∈ (canonicalWindows O).upperEnd i) :
    ridgeDepth O i (!yLowerEnd O i) (smoothTrack O i (1, ⟨x, hxW⟩)) = 0 := by
  have hb := squeezeScale_pos O i
  have hl := squeezeScale_le O i
  have hlev : level U (smoothTrack O i (1, ⟨x, hxW⟩)) = smoothSqueeze (squeezeScale O i) (level U x) :=
    smoothTrack_finish_level O i ⟨x, hxW⟩
  rw [← upperSide_eq] at hxE
  unfold yLowerEnd
  rcases sides_opposite (canonicalWindows O) i with ⟨hlo, hup⟩ | ⟨hlo, hup⟩
  · rw [hlo]; rw [hup] at hxE; obtain ⟨u, hu⟩ := hxE
    have h1 : level U x = 1 := by rw [← hu]; rfl
    change 1 - squeezeScale O i / 2 - level U (smoothTrack O i (1, ⟨x, hxW⟩)) = 0
    rw [hlev, h1, (smoothSqueeze_endpoints hb hl).2, sub_self]
  · rw [hlo]; rw [hup] at hxE; obtain ⟨p, hp⟩ := hxE
    have h0 : level U x = 0 := by rw [← hp]; rfl
    change level U (smoothTrack O i (1, ⟨x, hxW⟩)) - squeezeScale O i / 2 = 0
    rw [hlev, h0, (smoothSqueeze_endpoints hb hl).1, sub_self]

/-- Graded clause (a): canonical `SlabFaceMapsR2` on `jointPushR2 O B X i` for every `i : ℕ`. -/
theorem faceMaps_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)) := by
  let w := canonicalWindows O
  let L := jointLayoutR2 O B X
  let E := jointPushR2 O B X i
  have hfm : w.first i < w.middle i := ((canonical_selection O).1.2.2.1 i).1
  have hmf : w.middle i < w.finish i := ((canonical_selection O).1.2.2.1 i).2.1
  have hd : Disjoint (yChamber O i).carrier (ySlabMarksOf (designedFitR2 O) i).carrier :=
    (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
      (forward_Y_in_whole i hmf.le))).mono_right subset_union_left
  let Rlo_raw := productBandCornerRetraction (ySpec O i).rawMarking.lower_in
    (ySpec O i).rawMarking.lower_compact.isClosed
    (fun _ hx => (ySpec O i).rawMarking.side_in (Or.inl hx)) 0 (chamber_lowerFace_iff_lowBand (ySpec O i))
  let Rhi_raw := productBandCornerRetraction (ySpec O i).rawMarking.upper_in
    (ySpec O i).rawMarking.upper_compact.isClosed
    (fun _ hx => (ySpec O i).rawMarking.side_in (Or.inr hx)) 1 (chamber_upperFace_iff_highBand (ySpec O i))
  let Rlo_ch := transportCornerRetraction (rawMotionAt_homeo O i)
    (B := yChamber O i) (by rfl) (ySpec O i).rawMarking.lower_in (yChamber O i).lower_in (by rfl) Rlo_raw
  let Rhi_ch := transportCornerRetraction (rawMotionAt_homeo O i)
    (B := yChamber O i) (by rfl) (ySpec O i).rawMarking.upper_in (yChamber O i).upper_in (by rfl) Rhi_raw
  let Rlo := extendCornerRetractionLeft hd (yChamber O i).lower_in
    (ySlabMarksOf (designedFitR2 O) i).lower_in Rlo_ch
  let Rhi := extendCornerRetractionLeft hd (yChamber O i).upper_in
    (ySlabMarksOf (designedFitR2 O) i).upper_in Rhi_ch
  have hY_in_car : ∀ x : w.Y i, E.Ymap x ∈ (L.Yplus i).carrier := fun x => by
    rw [((a2_on_jointR2 O B X).2 i).1]; exact Or.inl (mem_range_self x)
  have hlo_in : w.Ylower i ⊆ w.Y i := B1X.rawLower_subset_Y hfm
  have hhi_in : w.Yupper i ⊆ w.Y i := B1X.rawUpper_subset_Y hfm
  refine ⟨⟨hY_in_car, hlo_in, hhi_in, Rlo, Rhi, ?_, ?_⟩⟩
  · intro x
    let y : W U := smoothTrack O i (1, ⟨x.val, forward_Y_in_whole i hmf.le (hlo_in x.property)⟩)
    have hyRaw : y ∈ rawY O i := ⟨⟨x.val, hlo_in x.property⟩, rfl⟩
    have hyCh : E.Ymap ⟨x.val, hlo_in x.property⟩ ∈ (yChamber O i).carrier := ⟨y, hyRaw, rfl⟩
    refine Or.inl ⟨hyCh, ?_⟩
    change (rawMotionAt_homeo O i).symm (E.Ymap ⟨x.val, hlo_in x.property⟩) ∈
      (ySpec O i).lowerFace ∪ (ySpec O i).lowBand.mark.side
    have hsym : (rawMotionAt_homeo O i).symm (E.Ymap ⟨x.val, hlo_in x.property⟩) = y :=
      (rawMotionAt_homeo O i).symm_apply_apply y
    rw [hsym]
    rcases x.property with ⟨_, hxE⟩ | hxF
    · have hg0 : ridgeDepth O i (yLowerEnd O i) y = 0 :=
        smoothTrack_on_lowerEnd O i (forward_Y_in_whole i hmf.le (hlo_in x.property)) hxE
      by_cases hcr : y ∈ (ySpec O i).lowBand.crop
      · right
        have hnM : 0 < cutIndex O i (ySpec O i).upperCut := Nat.zero_lt_of_lt hfm
        let Bbox := chosenBox O i ((ySpec O i).lowerEnd, (ySpec O i).upperCut) hnM
        have hcr' : y ∈ Bbox.localBox.region ∧ Bbox.depths.cut y ∈ Ioo (-Bbox.radius) Bbox.radius := by
          simpa only [ChamberSpec.lowBand, dite_eq_left hnM, sideBandOfBox, mem_inter_iff, mem_preimage] using hcr
        have hcut_le : Bbox.depths.cut y ≤ 0 :=
          ((rawYQZ_read Bbox.depths (chosenClearance_spec O i _).2.2 (Bbox.source_within hcr'.1)).1.1 hyRaw).2
        have hband : (ySpec O i).lowBand.mark.side =
            stripSet Bbox.localBox (bevelLine true Bbox.radius)
              (bevelLine_inBox true Bbox.radius_pos (by linarith [Bbox.radius_pos, Bbox.radius_small])) := by
          simp only [ChamberSpec.lowBand, dite_eq_left hnM, sideBandOfBox, productMarking, stripSet]; rfl
        rw [hband, stripSet_iff Bbox.localBox _ _ hcr'.1]
        let t : unitInterval := ⟨1 + Bbox.depths.cut y / Bbox.radius,
          ⟨by have h1 : -1 ≤ Bbox.depths.cut y / Bbox.radius := by
                rw [le_div_iff₀ Bbox.radius_pos]; linarith [hcr'.2.1]
              linarith,
           by have h2 : Bbox.depths.cut y / Bbox.radius ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg hcut_le Bbox.radius_pos.le
              linarith⟩⟩
        refine ⟨t, Prod.ext ?_ hg0.symm⟩
        change Bbox.radius * ((1 + Bbox.depths.cut y / Bbox.radius) - 1) = Bbox.depths.cut y
        field_simp [Bbox.radius_pos.ne']; ring
      · exact Or.inl (Or.inr ⟨⟨hyRaw, hg0⟩, hcr⟩)
    · exact Or.inl (Or.inl ⟨⟨x.val, hxF⟩, rfl⟩)
  · intro x
    let y : W U := smoothTrack O i (1, ⟨x.val, forward_Y_in_whole i hmf.le (hhi_in x.property)⟩)
    have hyRaw : y ∈ rawY O i := ⟨⟨x.val, hhi_in x.property⟩, rfl⟩
    have hyCh : E.Ymap ⟨x.val, hhi_in x.property⟩ ∈ (yChamber O i).carrier := ⟨y, hyRaw, rfl⟩
    refine Or.inl ⟨hyCh, ?_⟩
    change (rawMotionAt_homeo O i).symm (E.Ymap ⟨x.val, hhi_in x.property⟩) ∈
      (ySpec O i).upperFace ∪ (ySpec O i).highBand.mark.side
    have hsym : (rawMotionAt_homeo O i).symm (E.Ymap ⟨x.val, hhi_in x.property⟩) = y :=
      (rawMotionAt_homeo O i).symm_apply_apply y
    rw [hsym]
    rcases x.property with ⟨_, hxE⟩ | hxF
    · have hg0 : ridgeDepth O i (!(yLowerEnd O i)) y = 0 :=
        smoothTrack_on_upperEnd O i (forward_Y_in_whole i hmf.le (hhi_in x.property)) hxE
      by_cases hcr : y ∈ (ySpec O i).highBand.crop
      · right
        by_cases hnF : 0 < cutIndex O i (ySpec O i).lowerCut
        · let Bbox := chosenBox O i (!(ySpec O i).lowerEnd, (ySpec O i).lowerCut) hnF
          have hcr' : y ∈ Bbox.localBox.region ∧ Bbox.depths.cut y ∈ Ioo (-Bbox.radius) Bbox.radius := by
            simpa only [ChamberSpec.highBand, dite_eq_left hnF, sideBandOfBox, mem_inter_iff, mem_preimage] using hcr
          have hcut_ge : 0 ≤ Bbox.depths.cut y :=
            ((rawYQZ_read Bbox.depths (chosenClearance_spec O i _).2.2 (Bbox.source_within hcr'.1)).1.1 hyRaw).2
          have hband : (ySpec O i).highBand.mark.side =
              stripSet Bbox.localBox (bevelLine false Bbox.radius)
                (bevelLine_inBox false Bbox.radius_pos (by linarith [Bbox.radius_pos, Bbox.radius_small])) := by
            simp only [ChamberSpec.highBand, dite_eq_left hnF, sideBandOfBox, productMarking, stripSet]; rfl
          rw [hband, stripSet_iff Bbox.localBox _ _ hcr'.1]
          let t : unitInterval := ⟨Bbox.depths.cut y / Bbox.radius,
            ⟨div_nonneg hcut_ge Bbox.radius_pos.le,
             (div_le_one Bbox.radius_pos).2 hcr'.2.2.le⟩⟩
          refine ⟨t, Prod.ext ?_ hg0.symm⟩
          change Bbox.radius * ((Bbox.depths.cut y / Bbox.radius) - 0) = Bbox.depths.cut y
          field_simp [Bbox.radius_pos.ne']; ring
        · exfalso
          exact (by simpa only [ChamberSpec.highBand, dite_eq_right hnF, emptySideBand] using hcr : y ∈ ∅)
      · exact Or.inl (Or.inr ⟨⟨hyRaw, hg0⟩, hcr⟩)
    · exact Or.inl (Or.inl ⟨⟨x.val, hxF⟩, rfl⟩)

end Poincare4D.H2N
