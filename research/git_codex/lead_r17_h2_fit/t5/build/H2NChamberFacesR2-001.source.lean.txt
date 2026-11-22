import H2NChamberBevelR2
import H2KMotionTopology
import H2KMarkChamberCharts

/-! T2 (layer 3a): homeomorphism `rawMotionAt_homeo`, `lower`/`upper ⊆ frontier`,
free-band containment, and exact affine face & height reads inside both bevel boxes
(`lowBand` and `highBand`) of `yChamber` and `qChamber`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem rawMotionAt_surj (O : AnchoredOutput seed) (i : ℕ) (t : unitInterval) :
    Surjective (fun x => (rawMotionAt O i).move (t,x)) := by
  unfold rawMotionAt
  suffices h : ∀ l : List (Bool × CutRole),
      Surjective (fun x => (RawMotion.compose (l.map (rawPatch O i))).move (t,x)) from h _
  intro l
  induction l with
  | nil => exact surjective_id
  | cons j l ih => exact (rawPatch_surj O i j t).comp ih

def rawMotionAt_homeo (O : AnchoredOutput seed) (i : ℕ) : W U ≃ₜ W U :=
  let e := Equiv.ofBijective (rawMotionAt O i).finish
    ⟨(rawMotionAt O i).injective 1,rawMotionAt_surj O i 1⟩
  { toEquiv := e
    continuous_toFun := finish_continuous (rawMotionAt O i)
    continuous_invFun := continuous_def.2 fun Uo hUo => by
      have h : e.symm ⁻¹' Uo = (rawMotionAt O i).finish '' Uo := by
        ext x; constructor
        · intro hx; exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
        · rintro ⟨y,hy,rfl⟩; change e.symm (e y) ∈ Uo; rwa [e.symm_apply_apply]
      change IsOpen (e.symm ⁻¹' Uo); rw [h]; exact rawMotionAt_open O i 1 Uo hUo }

theorem not_mem_interior_of_zero_surj {S : Set (W U)} {f : W U → ℝ} {x : W U}
    (hb : x ∉ cylinderBoundary U) (hf : ContMDiffAt nativeModel 𝓘(ℝ) ∞ f x)
    (hf0 : f x = 0) (hnonneg : ∀ᶠ y in 𝓝 x, y ∈ S → 0 ≤ f y)
    (hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ) f x)) :
    x ∉ interior S := by
  intro hxI
  have hmin : IsLocalMin f x := by
    filter_upwards [isOpen_interior.mem_nhds hxI,hnonneg] with y hy hn
    rw [hf0]; exact hn (interior_subset hy)
  let e := extChartAt nativeModel x
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hb hmin
  have hzx : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hmin_c : IsLocalMin (f ∘ e.symm) (e x) := by
    filter_upwards [V.isOpen.mem_nhds hV] with z hz
    change f (e.symm (e x)) ≤ f (e.symm z)
    rw [hzx]; exact (hread z hz).2
  have hdiff : DifferentiableAt ℝ (f ∘ e.symm) (e x) := by
    have hsm : ContMDiffAt shellEuclidean 𝓘(ℝ) ∞ (f ∘ e.symm) (e x) :=
      (hzx.symm ▸ hf).comp (e x) ((contMDiffOn_extChartAt_symm x).contMDiffAt
        (Filter.mem_of_superset (V.isOpen.mem_nhds hV) fun z hz => (hread z hz).1))
    exact (hsm.mdifferentiableAt (by simp)).differentiableAt
  obtain ⟨v,hv⟩ := hsurj (1 : ℝ)
  have h0 : mfderiv nativeModel 𝓘(ℝ) f x v = 0 := by
    rw [← mark_chart_derivative x hdiff,hmin_c.fderiv_eq_zero]; rfl
  exact zero_ne_one (α := ℝ) (h0.symm.trans hv)

theorem yChamber_in_freeBand (O : AnchoredOutput seed) (i : ℕ) :
    (yChamber O i).carrier ⊆ freeBand O i := by
  rintro _ ⟨y,hy,rfl⟩
  exact (rawMotionAt O i).free 1 (smoothImage_free O i
    (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le) hy)

theorem qChamber_in_freeBand (O : AnchoredOutput seed) (i : ℕ) :
    (qChamber O i).carrier ⊆ freeBand O i := by
  rintro _ ⟨y,hy,rfl⟩
  exact (rawMotionAt O i).free 1 (smoothImage_free O i
    (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le) hy)

private theorem raw_face_sub_frontier (O : AnchoredOutput seed) (i : ℕ) {n m : ℕ} (hnm : n < m)
    (hS : O.ends.raw.tail n \ interior (O.ends.raw.tail m) ⊆ whole O i)
    {x : W U} (hx : x ∈ smoothImage O i hS)
    (hbd : (∃ s : Bool, ridgeDepth O i s x = 0) ∨
      (∃ z : W U, (z ∈ frontier (O.ends.raw.tail n) ∨ z ∈ frontier (O.ends.raw.tail m)) ∧
        ∃ hz : z ∈ whole O i, (smoothTrack O i) (1,⟨z,hz⟩) = x)) :
    x ∈ frontier (smoothImage O i hS) := by
  refine ⟨subset_closure hx,?_⟩
  have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (smoothImage_free O i hS hx)
  rcases hbd with ⟨s,hs⟩ | ⟨z,hzf,hzW,hzx⟩
  · refine not_mem_interior_of_zero_surj hnb (ridgeDepth_smooth O i s x) hs
      (Eventually.of_forall fun y hy => ?_) (mark_end_depth_rank O i s x)
    have hb := smoothImage_bounds O i hS hy
    cases s
    · exact sub_nonneg.2 hb.1
    · exact sub_nonneg.2 hb.2
  · have hb := smoothImage_bounds O i hS hx
    by_cases h0 : level U x = squeezeScale O i / 2
    · exact not_mem_interior_of_zero_surj hnb (ridgeDepth_smooth O i false x) (sub_eq_zero.2 h0)
        (Eventually.of_forall fun y hy => sub_nonneg.2 (smoothImage_bounds O i hS hy).1)
        (mark_end_depth_rank O i false x)
    · by_cases h1 : level U x = 1 - squeezeScale O i / 2
      · exact not_mem_interior_of_zero_surj hnb (ridgeDepth_smooth O i true x) (by change 1 - _ - _ = 0; linarith)
          (Eventually.of_forall fun y hy => sub_nonneg.2 (smoothImage_bounds O i hS hy).2)
          (mark_end_depth_rank O i true x)
      · have hM : x ∈ markBetweenCaps O i := ⟨lt_of_le_of_ne hb.1 (Ne.symm h0),lt_of_le_of_ne hb.2 h1⟩
        let R : W U → W U := markRelevel (inverseLevel O i)
        let D := a3ShellDepth O n m ∘ R
        have hRx : R x = z := by
          have h1' := markRelevel_read (mark_inverse_inside O i hM)
          apply Subtype.ext; apply Prod.ext
          · rw [h1'.1,← hzx]; rfl
          · apply Subtype.ext; change level U (R x) = level U z
            have hlev : level U x = smoothSqueeze (squeezeScale O i) (level U z) := by
              rw [← hzx,smoothTrack_finish_level]
            rw [h1'.2,hlev]; exact (squeezeIso (squeezeScale_pos O i)).symm_apply_apply (level U z)
        have hD0 : D x = 0 := by change a3ShellDepth O n m (R x) = 0; rw [hRx,a3ShellDepth_zero_iff]; exact hzf
        have hDsm : ContMDiffAt nativeModel 𝓘(ℝ) ∞ D x :=
          (a3ShellDepth_smooth O n m).contMDiffAt.comp x
            (markRelevel_smoothAt (inverseLevel_smooth O i) (mark_inverse_inside O i hM))
        have hDnn : ∀ᶠ y in 𝓝 x, y ∈ smoothImage O i hS → 0 ≤ D y := by
          filter_upwards [(markBetweenCaps_open O i).mem_nhds hM] with y hy hys
          exact (a3ShellDepth_mem O hnm _).1 ((mark_inverse_read O i hS hy).1 hys)
        have hRsurj : Surjective (mfderiv nativeModel nativeModel R x) := by
          let e := squeezeIso (squeezeScale_pos O i)
          exact markRelevel_surjective_derivative (inverseLevel_smooth O i) (smoothSqueeze_smooth _)
            e.symm_apply_apply e.apply_symm_apply
            ⟨by linarith [hM.1,squeezeScale_pos O i],by linarith [hM.2,squeezeScale_pos O i]⟩
            (mark_inverse_inside O i hM)
        have hDsurj : Surjective (mfderiv nativeModel 𝓘(ℝ) D x) := by
          change Surjective (mvfderiv nativeModel (a3ShellDepth O n m ∘ R) x)
          rw [mvfderiv_comp x ((a3ShellDepth_smooth O n m).mdifferentiableAt (by simp))
            ((markRelevel_smoothAt (inverseLevel_smooth O i) (mark_inverse_inside O i hM)).mdifferentiableAt (by simp))]
          exact (mark_noncritical_surjective _ _ (a3ShellDepth_regular O hnm (R x) hD0)).comp hRsurj
        exact not_mem_interior_of_zero_surj hnb hDsm hD0 hDnn hDsurj

theorem yChamber_faces_sub_frontier (O : AnchoredOutput seed) (i : ℕ) :
    (yChamber O i).lower ⊆ frontier (yChamber O i).carrier ∧
    (yChamber O i).upper ⊆ frontier (yChamber O i).carrier := by
  have hfr := (rawMotionAt_homeo O i).image_frontier (s := rawY O i)
  have hS := forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le
  have hnm := ((canonical_selection O).1.2.2.1 i).1
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    change (rawMotionAt_homeo O i) y ∈ frontier ((rawMotionAt_homeo O i) '' rawY O i)
    rw [← hfr]; refine mem_image_of_mem _ (raw_face_sub_frontier O i hnm hS ((ySpec O i).rawMarking.lower_in hy) ?_)
    rcases hy with ⟨z,rfl⟩ | ⟨hcap,_⟩
    · exact Or.inr ⟨z.val,Or.inl z.property,originalCut_in_whole O i .first z.property,rfl⟩
    · exact Or.inl ⟨(ySpec O i).lowerEnd,hcap.2⟩
  · rintro _ ⟨y,hy,rfl⟩
    change (rawMotionAt_homeo O i) y ∈ frontier ((rawMotionAt_homeo O i) '' rawY O i)
    rw [← hfr]; refine mem_image_of_mem _ (raw_face_sub_frontier O i hnm hS ((ySpec O i).rawMarking.upper_in hy) ?_)
    rcases hy with ⟨z,rfl⟩ | ⟨hcap,_⟩
    · exact Or.inr ⟨z.val,Or.inr z.property,originalCut_in_whole O i .middle z.property,rfl⟩
    · exact Or.inl ⟨!(ySpec O i).lowerEnd,hcap.2⟩

theorem qChamber_faces_sub_frontier (O : AnchoredOutput seed) (i : ℕ) :
    (qChamber O i).lower ⊆ frontier (qChamber O i).carrier ∧
    (qChamber O i).upper ⊆ frontier (qChamber O i).carrier := by
  have hfr := (rawMotionAt_homeo O i).image_frontier (s := rawQ O i)
  have hS := forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le
  have hnm := ((canonical_selection O).1.2.2.1 i).2.1
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    change (rawMotionAt_homeo O i) y ∈ frontier ((rawMotionAt_homeo O i) '' rawQ O i)
    rw [← hfr]; refine mem_image_of_mem _ (raw_face_sub_frontier O i hnm hS ((qSpec O i).rawMarking.lower_in hy) ?_)
    rcases hy with ⟨z,rfl⟩ | ⟨hcap,_⟩
    · exact Or.inr ⟨z.val,Or.inl z.property,originalCut_in_whole O i .middle z.property,rfl⟩
    · exact Or.inl ⟨(qSpec O i).lowerEnd,hcap.2⟩
  · rintro _ ⟨y,hy,rfl⟩
    change (rawMotionAt_homeo O i) y ∈ frontier ((rawMotionAt_homeo O i) '' rawQ O i)
    rw [← hfr]; refine mem_image_of_mem _ (raw_face_sub_frontier O i hnm hS ((qSpec O i).rawMarking.upper_in hy) ?_)
    rcases hy with ⟨z,rfl⟩ | ⟨hcap,_⟩
    · exact Or.inr ⟨z.val,Or.inr z.property,originalCut_in_whole O i .finish z.property,rfl⟩
    · exact Or.inl ⟨!(qSpec O i).lowerEnd,hcap.2⟩

theorem rawCut_box_iff (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (hn : 0 < cutIndex O i j.2) {y : W U} (hy : y ∈ (chosenBox O i j hn).localBox.region) :
    y ∈ rawCut O i j.2 ↔ 0 ≤ ridgeDepth O i j.1 y ∧ (chosenBox O i j hn).depths.cut y = 0 := by
  let B := chosenBox O i j hn
  have hC : chosenClearance O i j ⊆ germRegion O i j := (chosenClearance_spec O i j).2.2
  have hyC : y ∈ chosenClearance O i j := B.source_within hy
  rw [rawCut,smoothImage_germ_read O i (originalCut_in_whole O i j.2) (hC hyC)]
  refine and_congr_right fun hg => ?_
  have he : y ∈ endReadBand (squeezeScale O i) j.1 := by
    rcases j with ⟨s,k⟩; cases s
    · exact ⟨sub_nonneg.1 hg,(hC hyC).1.2.le⟩
    · exact ⟨(hC hyC).1.1,(hC hyC).1.2.1.le,sub_nonneg.1 hg⟩
  have hr := B.depths.read ⟨hyC,he⟩
  change B.depths.cut y = (a3TailDepth O (cutIndex O i j.2)).value (endRead (squeezeScale O i) j.1 y) at hr
  rw [hr,a3TailDepth_zero_iff]; rfl

theorem capAt_off_ridgeRegion (O : AnchoredOutput seed) (i : ℕ) (s : Bool) {S : Set (W U)}
    {y : W U} (hrg : y ∈ ridgeRegion O i s) : y ∉ capAt O i (!s) S := by
  intro hc; have hb := squeezeScale_le O i
  cases s
  · have hlt : level U y < 3 * squeezeScale O i / 4 := hrg.2
    have : 1 - squeezeScale O i / 2 - level U y = 0 := hc.2; linarith
  · have hgt : 1 - 3 * squeezeScale O i / 4 < level U y := hrg.2.1
    have : level U y - squeezeScale O i / 2 = 0 := hc.2; linarith

/-- Shared preimage & bevel-push coordinate read in any cross-marked `chosenBox`. -/
theorem chamber_bevelBox_pre (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (hn : 0 < cutIndex O i j.2) (hcross : sameMark O i j = false)
    {x : W U} (hx : x ∈ (chosenBox O i j hn).localBox.region) :
    let B := chosenBox O i j hn
    ∃ y ∈ B.localBox.region, (rawMotionAt O i).finish y = x ∧
      B.depths.cut x = B.depths.cut y ∧
      (0 ≤ ridgeDepth O i j.1 y ↔ bevelRise B.radius (B.depths.cut y) ≤ ridgeDepth O i j.1 x) ∧
      (ridgeDepth O i j.1 y = 0 ↔ ridgeDepth O i j.1 x = bevelRise B.radius (B.depths.cut y)) := by
  dsimp only
  let B := chosenBox O i j hn
  let hC := (chosenClearance_spec O i j).2.2
  obtain ⟨y,hy⟩ := rawMotionAt_surj O i 1 x
  have h1 : x ∈ ((rawMotionAt O i).finish '' {y}) ∩ chosenClearance O i j := ⟨⟨y,rfl,hy⟩,B.source_within hx⟩
  rw [rawMotionAt_image,rawPatch_of_positive O i j hn] at h1
  obtain ⟨⟨y',hy',hpx'⟩,_⟩ := h1
  have hpx : (B.motion hC).finish y = x := (mem_singleton_iff.1 hy') ▸ hpx'
  have hyC : y ∈ chosenClearance O i j := by
    by_contra hnc
    have he : (B.motion hC).move (1,y) = x := hpx
    rw [B.motion_off hC 1 hnc] at he; exact hnc (he ▸ B.source_within hx)
  have hyR : y ∈ B.localBox.region :=
    (B.chartMotion.paste_mem_source_iff 1 y).1 (show (B.motion hC).finish y ∈ B.localBox.region by rw [hpx]; exact hx)
  have hread : (B.depths.cut x,ridgeDepth O i j.1 x) =
      Prod.swap (pairedBevel B.radius (1,(ridgeDepth O i j.1 y,B.depths.cut y))) := by
    rw [← hpx]
    have hp := profileLift_read B.localBox (ridgeAt_compact O i j) B.radius_small
      (profileFor O i j B.radius_pos) 1 hyR
    change (B.depths.cut (B.chartMotion.paste (1,y)),ridgeDepth O i j.1 (B.chartMotion.paste (1,y))) = _
    exact hp.trans (by simp [profileFor,hcross,swapProfile,conjProfile,bevelProfile,swapPlane])
  have hfx : B.depths.cut x = B.depths.cut y := congrArg Prod.fst hread
  have hgx : (pairedBevel B.radius (1,(ridgeDepth O i j.1 y,B.depths.cut y))).1 = ridgeDepth O i j.1 x :=
    (congrArg Prod.snd hread).symm
  have hzero (f : ℝ) : (pairedBevel B.radius (1,(0,f))).1 = bevelRise B.radius f := by
    simp [pairedBevel,rimGate_plateau B.radius_pos (show |(0:ℝ)| ≤ 4*B.radius by simp; positivity [B.radius_pos])]
  refine ⟨y,hyR,hy,hfx,?_,?_⟩
  · have hst := (pairedBevel_fiber_strict B.radius_pos 1 (B.depths.cut y)).le_iff_le (a := 0) (b := ridgeDepth O i j.1 y)
    rw [hzero,hgx] at hst; exact hst.symm
  · have hinj := (pairedBevel_fiber_strict B.radius_pos 1 (B.depths.cut y)).injective.eq_iff (a := ridgeDepth O i j.1 y) (b := 0)
    rw [hzero,hgx] at hinj; exact hinj.symm

/-- Exact box-local face & side-height read for `S.lowBand` (`capLower = true`). -/
theorem chamber_lowBand_faces (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hn : 0 < cutIndex O i S.upperCut) (hcross : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hraw : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hn).depths.cut y ≤ 0) :
    let j := (S.lowerEnd,S.upperCut)
    let B := chosenBox O i j hn
    let M := markImage (rawMotionAt O i) S.rawMarking
    ∀ x ∈ B.localBox.region,
      (x ∈ M.carrier ↔ 0 ≤ ridgeDepth O i j.1 x ∧ B.depths.cut x ≤ 0 ∧ B.radius ≤ ridgeDepth O i j.1 x - B.depths.cut x) ∧
      (x ∈ M.side ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x - B.depths.cut x = B.radius) ∧
      (x ∈ M.lower ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x = 0) ∧
      (x ∈ M.upper ↔ x ∈ M.carrier ∧ B.depths.cut x = 0) ∧
      (∀ hx : x ∈ M.side, bevelHeight true (B.depths.cut x,ridgeDepth O i j.1 x) = ((M.side_chart ⟨x,hx⟩).2 : ℝ)) := by
  dsimp only; let j := (S.lowerEnd,S.upperCut); let B := chosenBox O i j hn
  let M := markImage (rawMotionAt O i) S.rawMarking; let hC := (chosenClearance_spec O i j).2.2
  intro x hx
  obtain ⟨y,hy,hxy,hfx,hg_iff,hg0_iff⟩ := chamber_bevelBox_pre O i j hn hcross hx
  have hcar : x ∈ M.carrier ↔ 0 ≤ ridgeDepth O i j.1 x ∧ B.depths.cut x ≤ 0 ∧ B.radius ≤ ridgeDepth O i j.1 x - B.depths.cut x := by
    have h1 : x ∈ M.carrier ↔ y ∈ S.carrier :=
      ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyS => ⟨y,hyS,hxy⟩⟩
    rw [h1,hraw y (B.source_within hy),hg_iff,← hfx]
    constructor
    · rintro ⟨hg,hf⟩; rw [bevelRise,abs_of_nonpos hf,max_le_iff] at hg; exact ⟨hg.1,hf,by linarith [hg.2]⟩
    · rintro ⟨hg,hf,hs⟩; refine ⟨?_,hf⟩; rw [bevelRise,abs_of_nonpos hf,max_le_iff]; exact ⟨hg,by linarith⟩
  have hlow_band : S.lowBand = sideBandOfBox B hC true (fun _ hz hg hf => S.readUpper _ hC hz hg hf) := by
    dsimp only [ChamberSpec.lowBand]; rw [dite_eq_left hn]
  have hlow_side_iff : y ∈ S.lowBand.mark.side ↔
      ridgeDepth O i j.1 y = 0 ∧ -B.radius ≤ B.depths.cut y ∧ B.depths.cut y ≤ 0 := by
    rw [hlow_band]; dsimp only [sideBandOfBox,productMarking]
    let K := ridgeAt O i j; let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
    let l := bevelLine true B.radius
    have hl : ∀ t, l t ∈ depthBox B.scale := bevelLine_inBox true B.radius_pos (by linarith [B.radius_pos,B.radius_small])
    constructor
    · rintro ⟨⟨k,t⟩,hkt⟩; have hrd := stripParam_read B.localBox l hl (k,t); rw [hkt] at hrd
      have h1 : B.depths.cut y = B.radius * ((t : ℝ) - 1) := congrArg Prod.fst hrd
      exact ⟨congrArg Prod.snd hrd,by nlinarith [B.radius_pos,t.property.1],by nlinarith [B.radius_pos,t.property.2]⟩
    · rintro ⟨hg0,hf1,hf2⟩
      let t : unitInterval := ⟨1 + B.depths.cut y / B.radius,
        ⟨by have hdiv := div_le_div_of_nonneg_right hf1 B.radius_pos.le
            rw [neg_div,div_self B.radius_pos.ne'] at hdiv; linarith,
         by have : B.depths.cut y / B.radius ≤ 0 := div_nonpos_of_nonpos_of_nonneg hf2 B.radius_pos.le; linarith⟩⟩
      let E := B.localBox.prodChart
      have hEy : E y = ((E y).1,l t) := Prod.ext rfl (Prod.ext (by
        change B.depths.cut y = B.radius * ((1 + B.depths.cut y / B.radius) - 1); field_simp [B.radius_pos.ne']; ring) hg0)
      exact ⟨((E y).1,t),by change E.symm ((E y).1,l t) = y; rw [← hEy,E.left_inv hy]⟩
  have hncap : y ∉ capAt O i (!S.lowerEnd) S.carrier := capAt_off_ridgeRegion O i S.lowerEnd (hC (B.source_within hy)).1
  have hnot_high : y ∉ S.highBand.mark.side := fun hh => hncap (S.highBand.carrier_in (S.highBand.side_eq ▸ hh))
  have hside : x ∈ M.side ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x - B.depths.cut x = B.radius := by
    have h1 : x ∈ M.side ↔ y ∈ S.lowBand.mark.side :=
      (⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyS => ⟨y,hyS,hxy⟩⟩ :
        x ∈ M.side ↔ y ∈ S.lowBand.mark.side ∪ S.highBand.mark.side).trans (or_iff_left hnot_high)
    rw [h1,hlow_side_iff,hcar,hg0_iff,← hfx]
    constructor
    · rintro ⟨hge,hf1,hf2⟩; rw [bevelRise,abs_of_nonpos hf2,max_eq_right (by linarith)] at hge
      exact ⟨⟨by linarith,hf2,by linarith⟩,by linarith⟩
    · rintro ⟨⟨hg,hf,hs⟩,heq⟩; rw [bevelRise,abs_of_nonpos hf,max_eq_right (by linarith)]
      exact ⟨by linarith,by linarith,hf⟩
  have hlow : x ∈ M.lower ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x = 0 := by
    have h1 : x ∈ M.lower ↔ y ∈ S.lowerFace :=
      ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyL => ⟨y,hyL,hxy⟩⟩
    have hncut : y ∉ rawCut O i S.lowerCut := otherCut_off_germ O i S.cut_ne (hC (B.source_within hy))
    rw [h1,ChamberSpec.lowerFace,mem_union,or_iff_right hncut,hlow_band]; dsimp only [sideBandOfBox]
    change (y ∈ capAt O i S.lowerEnd S.carrier ∧ ¬ (y ∈ B.localBox.region ∧ B.depths.cut y ∈ Ioo (-B.radius) B.radius)) ↔ _
    rw [hcar,capAt,mem_inter_iff,mem_preimage,mem_singleton_iff,hraw y (B.source_within hy),hg0_iff,← hfx]
    have hyB : y ∈ B.localBox.region := hy
    simp only [hyB,true_and,mem_Ioo,not_and_or,not_lt]
    constructor
    · rintro ⟨⟨⟨_,hf⟩,hge⟩,hcr⟩
      have hf' : B.depths.cut x ≤ -B.radius := hcr.resolve_right (by linarith [B.radius_pos])
      rw [bevelRise,abs_of_nonpos hf,max_eq_left (by linarith)] at hge; exact ⟨⟨hge.ge,hf,by linarith⟩,hge⟩
    · rintro ⟨⟨_,hf,hs⟩,hg0⟩
      have hf' : B.depths.cut x ≤ -B.radius := by linarith
      have hg0y : ridgeDepth O i j.1 y = 0 := hg0_iff.2 (by
        rw [← hfx,bevelRise,abs_of_nonpos hf,max_eq_left (by linarith)]; exact hg0)
      rw [bevelRise,abs_of_nonpos hf,max_eq_left (by linarith)]
      exact ⟨⟨⟨hg0y.ge,hf⟩,hg0⟩,Or.inl hf'⟩
  have hupp : x ∈ M.upper ↔ x ∈ M.carrier ∧ B.depths.cut x = 0 := by
    have h1 : x ∈ M.upper ↔ y ∈ S.upperFace :=
      ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyU => ⟨y,hyU,hxy⟩⟩
    rw [h1,ChamberSpec.upperFace,mem_union,or_iff_left fun h => hncap h.1,rawCut_box_iff O i j hn hy,hg_iff,hcar,← hfx]
    constructor
    · rintro ⟨hg,hf0⟩; rw [hf0,bevelRise,abs_zero,sub_zero,max_eq_right B.radius_pos.le] at hg
      exact ⟨⟨by linarith [B.radius_pos],hf0.le,by linarith⟩,hf0⟩
    · rintro ⟨⟨hg,_,hs⟩,hf0⟩; refine ⟨?_,hf0⟩
      rw [hf0,bevelRise,abs_zero,sub_zero,max_eq_right B.radius_pos.le]; linarith
  refine ⟨hcar,hside,hlow,hupp,fun hxS => ?_⟩
  have hyS : y ∈ S.lowBand.mark.side := by
    obtain ⟨z,hz,he⟩ := hxS; have hzy : z = y := (rawMotionAt O i).injective 1 (he.trans hxy.symm)
    subst hzy; exact hz.resolve_right hnot_high
  have hmb := rawMotionAt_sideBand_read O i j hn hcross true (fun _ hz hg hf => S.readUpper _ hC hz hg hf) (hlow_band ▸ hyS)
  rw [hxy] at hmb
  obtain ⟨hxS',hch1'⟩ := markImage_side_read (rawMotionAt O i) S.rawMarking ⟨y,Or.inl hyS⟩
  have hch2 : ((S.rawMarking.side_chart ⟨y,Or.inl hyS⟩).2 : ℝ) = ((S.lowBand.mark.side_chart ⟨y,hyS⟩).2 : ℝ) := by
    change ((sumSide S.lowBand.mark S.highBand.mark S.bands_disjoint ⟨y,Or.inl hyS⟩).2 : ℝ) = _
    dsimp only [sumSide]; rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.trans_apply]
    have hsym : (unionHomeo S.lowBand.mark.side_compact S.highBand.mark.side_compact
        (S.bands_disjoint.mono S.lowBand.mark.side_in S.highBand.mark.side_in)).symm ⟨y,Or.inl hyS⟩ =
        Sum.inl ⟨y,hyS⟩ := (unionHomeo _ _ _).symm_apply_apply (Sum.inl ⟨y,hyS⟩)
    rw [hsym]; rfl
  have hch3 : ∀ (b1 b2 : RawSideBand O i j true S.carrier) (hb : b1 = b2) (h1 : y ∈ b1.mark.side),
      ((b1.mark.side_chart ⟨y,h1⟩).2 : ℝ) = ((b2.mark.side_chart ⟨y,hb ▸ h1⟩).2 : ℝ) := by
    rintro _ _ rfl _; rfl
  rw [hmb.2.2,← hch3 _ _ hlow_band hyS,← hch2,← hch1']
  exact congrArg (fun p : M.side => ((M.side_chart p).2 : ℝ)) (Subtype.ext hxy)

end Poincare4D.H2N
