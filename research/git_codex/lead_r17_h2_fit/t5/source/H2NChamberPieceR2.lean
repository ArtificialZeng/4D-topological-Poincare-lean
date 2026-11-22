import H2NModelBridge
import H2KBevelGerm

/-! T4(b), pushed raw chambers (layer 1): `CorneredPiece` on the pushed raw Y and Q
chambers `yChamber` and `qChamber`, frontier coverage, and disjointness of `lower`
and `upper` faces. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def yChamber (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  markImage (rawMotionAt O i) (ySpec O i).rawMarking

def qChamber (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  markImage (rawMotionAt O i) (qSpec O i).rawMarking

/-- Restrict a `ShellLocalChart` on `S ∪ T` (with `T` closed and disjoint from `S`)
to the clopen summand `S`. -/
private def restrictShellChart {S T C : Set (W U)} (hT : IsClosed T) (hd : Disjoint S T)
    (x : S) (A : ShellLocalChart C (⟨x.val,Or.inl x.property⟩ : (S ∪ T : Set (W U)))) :
    ShellLocalChart C x := by
  classical
  let Uopen : Set (S ∪ T : Set (W U)) := {y | y.val ∉ T}
  have hU_open : IsOpen Uopen := hT.isOpen_compl.preimage continuous_subtype_val
  let e : S ≃ₜ Uopen :=
    { toFun := fun y => ⟨⟨y.val,Or.inl y.property⟩,fun h => disjoint_left.1 hd y.property h⟩
      invFun := fun y => ⟨y.val.val,y.val.property.resolve_right y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let c0 := A.chart.restrOpen Uopen hU_open
  let inc : S → (S ∪ T : Set (W U)) := fun y => (e y).val
  have hinc_cont : Continuous inc := continuous_subtype_val.comp e.continuous
  let c : OpenPartialHomeomorph S Corner5 :=
    { toFun := fun y => c0 (inc y)
      invFun := fun z => if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x
      source := inc ⁻¹' c0.source
      target := c0.target
      map_source' := fun y hy => c0.map_source hy
      map_target' := fun z hz => by
        change inc (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x) ∈ c0.source
        rw [dite_eq_left hz]; change (e (e.symm ⟨c0.symm z,(c0.map_target hz).2⟩)).val ∈ c0.source
        rw [e.apply_symm_apply]; exact c0.map_target hz
      left_inv' := fun y hy => by
        have ht : c0 (inc y) ∈ c0.target := c0.map_source hy
        change (if h : c0 (inc y) ∈ c0.target then e.symm ⟨c0.symm (c0 (inc y)),(c0.map_target h).2⟩ else x) = y
        rw [dite_eq_left ht]
        have h1 : (⟨c0.symm (c0 (inc y)),(c0.map_target ht).2⟩ : Uopen) = e y :=
          Subtype.ext (c0.left_inv hy)
        rw [h1,e.symm_apply_apply]
      right_inv' := fun z hz => by
        change c0 (inc (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x)) = z
        rw [dite_eq_left hz]
        change c0 (e (e.symm ⟨c0.symm z,(c0.map_target hz).2⟩)).val = z
        rw [e.apply_symm_apply]; exact c0.right_inv hz
      open_source := c0.open_source.preimage hinc_cont
      open_target := c0.open_target
      continuousOn_toFun := c0.continuousOn.comp hinc_cont.continuousOn fun _ h => h
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        exact (continuous_subtype_val.comp_continuousOn c0.continuousOn_symm).congr fun z hz => by
          change (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x).val = (c0.symm z).val
          rw [dite_eq_left hz]; rfl }
  refine ⟨c,⟨A.center,fun h => disjoint_left.1 hd x.property h⟩,A.domain,A.forward,A.forward_smooth,
    fun y hy => A.source_in (inc y) hy.1,fun y hy => A.forward_eq (inc y) hy.1,?_,A.corner⟩
  exact (A.inverse_smooth.mono (by intro z hz; exact hz.1)).congr fun z hz => by
    change (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x).val = (A.chart.symm z).val
    rw [dite_eq_left hz]; rfl

theorem yChamber_piece (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (CorneredPiece (yChamber O i).carrier) := by
  let B0 : ℕ → RelTriad U := fun _ => emptyMarking
  have hY : ∀ x : (yChamber O i).carrier, HasMarkChart x := by
    intro x
    let hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
      (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le))).mono_right subset_union_left
    obtain ⟨C,⟨A⟩⟩ := joint_y_chamber_chartOf (designedFitR2 O) B0 B0 i ⟨x.val,Or.inl x.property⟩ x.property
    exact ⟨C,⟨restrictShellChart (ySlabMarksOf (designedFitR2 O) i).compact.isClosed hd x A⟩⟩
  exact ⟨markCorneredPieceOfCharts hY⟩

theorem qChamber_piece (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (CorneredPiece (qChamber O i).carrier) := by
  let B0 : ℕ → RelTriad U := fun _ => emptyMarking
  have hQ : ∀ x : (qChamber O i).carrier, HasMarkChart x := by
    intro x
    let hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
      (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le))).mono_right subset_union_right
    obtain ⟨C,⟨A⟩⟩ := joint_q_chamber_chartOf (designedFitR2 O) B0 B0 i ⟨x.val,Or.inl x.property⟩ x.property
    exact ⟨C,⟨restrictShellChart (qSlabMarksOf (designedFitR2 O) i).compact.isClosed hd x A⟩⟩
  exact ⟨markCorneredPieceOfCharts hQ⟩

private theorem frontier_left_of_disjoint_closed {A B FA FB : Set (W U)}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (hFB : FB ⊆ B)
    (hF : frontier (A ∪ B) ⊆ FA ∪ FB) : frontier A ⊆ FA := by
  intro x hx
  have hxA : x ∈ A := hA.frontier_subset hx
  have hxF : x ∈ frontier (A ∪ B) := by
    refine ⟨subset_closure (Or.inl hxA),fun hi => hx.2 ?_⟩
    exact interior_maximal (t := interior (A ∪ B) ∩ Bᶜ) (fun y hy => (interior_subset hy.1).resolve_right hy.2)
      (isOpen_interior.inter hB.isOpen_compl) ⟨hi,fun h => disjoint_left.1 hd hxA h⟩
  exact (hF hxF).resolve_right fun h => disjoint_left.1 hd hxA (hFB h)

theorem yChamber_frontier (O : AnchoredOutput seed) (i : ℕ) :
    frontier (yChamber O i).carrier ⊆ (yChamber O i).boundary := by
  let B0 : ℕ → RelTriad U := fun _ => emptyMarking
  have hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
    (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le))).mono_right subset_union_left
  exact frontier_left_of_disjoint_closed (yChamber O i).compact.isClosed
    (ySlabMarksOf (designedFitR2 O) i).compact.isClosed hd (boundary_in_carrier _)
    (joint_frontier_markedR2 O B0 B0 i).1

theorem qChamber_frontier (O : AnchoredOutput seed) (i : ℕ) :
    frontier (qChamber O i).carrier ⊆ (qChamber O i).boundary := by
  let B0 : ℕ → RelTriad U := fun _ => emptyMarking
  have hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
    (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le))).mono_right subset_union_right
  exact frontier_left_of_disjoint_closed (qChamber O i).compact.isClosed
    (qSlabMarksOf (designedFitR2 O) i).compact.isClosed hd (boundary_in_carrier _)
    (joint_frontier_markedR2 O B0 B0 i).2

private theorem rawCut_zero_empty (O : AnchoredOutput seed) (i : ℕ) (k : CutRole)
    (h0 : cutIndex O i k = 0) : rawCut O i k = ∅ := by
  ext x; simp only [mem_empty_iff_false,iff_false]
  rintro ⟨z,hz⟩
  let p : W U := z.val
  have hfr : p ∈ frontier (O.ends.raw.tail (cutIndex O i k)) := z.property
  rw [h0,O.ends.raw.zero,frontier_univ] at hfr; exact hfr

private theorem rawCut_inter_capAt_in_ridge (O : AnchoredOutput seed) (i : ℕ) (s : Bool)
    (k : CutRole) {S : Set (W U)} {x : W U} (hc : x ∈ rawCut O i k) (hp : x ∈ capAt O i s S) :
    x ∈ ridgeAt O i (s,k) := by
  obtain ⟨z,hz⟩ := hc
  have hb := squeezeScale_pos O i
  have hl := squeezeScale_le O i
  have h4 : squeezeScale O i ≤ 1/4 := hl.trans (by norm_num)
  have hlev : level U x = smoothSqueeze (squeezeScale O i) (level U z.val) := by
    rw [← hz,smoothTrack_finish_level]
  cases s with
  | false =>
    have h0 : level U x = squeezeScale O i / 2 := sub_eq_zero.1 hp.2
    have hze : level U z.val = 0 := by
      have h1 := (smoothSqueeze_endpoints hb hl).1
      exact (smoothSqueeze_strict hb).injective (hlev.symm.trans (h0.trans h1.symm))
    refine ⟨z.val.val.1,?_,?_⟩
    · have hzb : bottom (U : Set P) z.val.val.1 = z.val := Subtype.ext (Prod.ext rfl (Subtype.ext hze.symm))
      change bottom (U : Set P) z.val.val.1 ∈ frontier (O.ends.raw.tail (cutIndex O i k))
      rw [hzb]; exact z.property
    · apply Subtype.ext; apply Prod.ext
      · rw [← hz]; rfl
      · apply Subtype.ext; change level U (bottomSlice U hb h4 z.val.val.1) = level U x
        rw [bottomSlice_level,h0]
  | true =>
    have h1 : level U x = 1 - squeezeScale O i / 2 := by linarith [show 1 - squeezeScale O i / 2 - level U x = 0 from hp.2]
    have hze : level U z.val = 1 := by
      have h2 := (smoothSqueeze_endpoints hb hl).2
      exact (smoothSqueeze_strict hb).injective (hlev.symm.trans (h1.trans h2.symm))
    have hzU : z.val.val.1 ∈ (U : Set P) := z.val.property.resolve_left (fun h => (not_lt_of_ge hze.ge) h)
    refine ⟨⟨z.val.val.1,hzU⟩,?_,?_⟩
    · have hzt : top (U : Set P) ⟨z.val.val.1,hzU⟩ = z.val := Subtype.ext (Prod.ext rfl (Subtype.ext hze.symm))
      change top (U : Set P) ⟨z.val.val.1,hzU⟩ ∈ frontier (O.ends.raw.tail (cutIndex O i k))
      rw [hzt]; exact z.property
    · apply Subtype.ext; apply Prod.ext
      · rw [← hz]; rfl
      · apply Subtype.ext; change level U (topSlice U hb h4 ⟨z.val.val.1,hzU⟩) = level U x
        rw [topSlice_level,h1]

theorem chamber_lower_upper_disjoint (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hlt : cutIndex O i S.lowerCut < cutIndex O i S.upperCut) :
    Disjoint (markImage (rawMotionAt O i) S.rawMarking).lower
      (markImage (rawMotionAt O i) S.rawMarking).upper := by
  apply disjoint_left.2
  rintro _ ⟨x,hxL,rfl⟩ ⟨y,hxU,he⟩
  have hyx : y = x := (rawMotionAt O i).injective 1 he
  rw [hyx] at hxU
  rcases hxL with hxL | hxL <;> rcases hxU with hxU | hxU
  · obtain ⟨z₁,hz₁⟩ := hxL; obtain ⟨z₂,hz₂⟩ := hxU
    have he : z₁.val = z₂.val := by
      apply Subtype.ext; apply Prod.ext
      · change z₁.val.val.1 = z₂.val.val.1
        have h1 : x.val.1 = z₁.val.val.1 := by rw [← hz₁]; rfl
        have h2 : x.val.1 = z₂.val.val.1 := by rw [← hz₂]; rfl
        exact h1.symm.trans h2
      · apply Subtype.ext
        have h1 : level U x = smoothSqueeze (squeezeScale O i) (level U z₁.val) := by rw [← hz₁,smoothTrack_finish_level]
        have h2 : level U x = smoothSqueeze (squeezeScale O i) (level U z₂.val) := by rw [← hz₂,smoothTrack_finish_level]
        exact (smoothSqueeze_strict (squeezeScale_pos O i)).injective (h1.symm.trans h2)
    have hcl := (O.ends.raw.closed (cutIndex O i S.upperCut)).frontier_subset z₂.property
    exact z₁.property.2 (he ▸ e1a_nested_interior O hlt hcl)
  · by_cases hn : 0 < cutIndex O i S.lowerCut
    · have hr := rawCut_inter_capAt_in_ridge O i (!S.lowerEnd) S.lowerCut hxL hxU.1
      let B := chosenBox O i (!S.lowerEnd,S.lowerCut) hn
      have hreg : x ∈ B.localBox.region := B.localBox.K_in hr
      have hcut0 : B.depths.cut x = 0 := congrArg Prod.fst ((B.depths.zero_iff x (B.source_within hreg)).2 hr)
      have hcrop : x ∈ S.highBand.crop := by
        dsimp only [ChamberSpec.highBand]; rw [dite_eq_left hn]
        exact ⟨hreg,by change B.depths.cut x ∈ Ioo (-B.radius) B.radius; rw [hcut0]; exact ⟨neg_lt_zero.2 B.radius_pos,B.radius_pos⟩⟩
      exact hxU.2 hcrop
    · rw [rawCut_zero_empty O i S.lowerCut (Nat.eq_zero_of_not_pos hn)] at hxL; exact hxL
  · by_cases hn : 0 < cutIndex O i S.upperCut
    · have hr := rawCut_inter_capAt_in_ridge O i S.lowerEnd S.upperCut hxU hxL.1
      let B := chosenBox O i (S.lowerEnd,S.upperCut) hn
      have hreg : x ∈ B.localBox.region := B.localBox.K_in hr
      have hcut0 : B.depths.cut x = 0 := congrArg Prod.fst ((B.depths.zero_iff x (B.source_within hreg)).2 hr)
      have hcrop : x ∈ S.lowBand.crop := by
        dsimp only [ChamberSpec.lowBand]; rw [dite_eq_left hn]
        exact ⟨hreg,by change B.depths.cut x ∈ Ioo (-B.radius) B.radius; rw [hcut0]; exact ⟨neg_lt_zero.2 B.radius_pos,B.radius_pos⟩⟩
      exact hxL.2 hcrop
    · rw [rawCut_zero_empty O i S.upperCut (Nat.eq_zero_of_not_pos hn)] at hxU; exact hxU
  · exact disjoint_left.1 (capAt_opposite O i S.lowerEnd S.carrier S.carrier) hxL.1 hxU.1

end Poincare4D.H2N
