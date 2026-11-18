import H1I3AttachingTipContacts
import H1I3MatchedLocalStrips

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

theorem tipPhase_smooth (T : PreparedTipPair R m b N s L A) (first : Bool) :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (tipPhase T first) := by
  exact markedCircleParam.contMDiff.comp
    (AddCircle.contMDiff_coe.comp (contMDiff_const.add (contMDiff_const.mul contMDiff_id)))

theorem tip_local_angle_coordinate (T : PreparedTipPair R m b N s L A) (first : Bool)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1/8 : ℝ) (1/8)) :
    ∃ (O : Set Circle) (x : Circle → ℝ), IsOpen O ∧ tipPhase T first x₀ ∈ O ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ) ∞ x O ∧
      MapsTo x O tipInterval ∧ ∀ z ∈ O, tipPhase T first (x z) = z := by
  let h : ℝ := if first then 0 else 1/2
  let θ := h+T.ε*x₀
  obtain ⟨Φ,hΦθ,hΦ⟩ := AddCircle.isLocalDiffeomorph_coe θ
  let B : Set Circle := markedCircleParam.symm ⁻¹' Φ.target
  let x (z : Circle) := (Φ.symm (markedCircleParam.symm z)-h)/T.ε
  have hoB : IsOpen B := Φ.open_target.preimage markedCircleParam.symm.continuous
  have hs : ContMDiffOn (𝓡 1) 𝓘(ℝ) ∞ x B :=
    ((Φ.symm.contMDiffOn_toFun.comp markedCircleParam.symm.contMDiff.contMDiffOn
      (fun _ hz => hz)).sub contMDiffOn_const).div_const _
  let O := B ∩ x ⁻¹' Ioo (-1/8:ℝ) (1/8)
  refine ⟨O,x,hs.continuousOn.isOpen_inter_preimage hoB isOpen_Ioo,?_,hs.mono inter_subset_left,?_,?_⟩
  · have he : markedCircleParam.symm (tipPhase T first x₀) = Φ θ := by
      rw [tipPhase,Diffeomorph.symm_apply_apply]
      exact hΦ hΦθ
    have he₀ : x (tipPhase T first x₀) = x₀ := by
      change (Φ.symm (markedCircleParam.symm (tipPhase T first x₀))-h)/T.ε = x₀
      have hΦleft : (Φ.symm : Circle1 → ℝ) (Φ θ) = θ := Φ.toPartialEquiv.left_inv hΦθ
      rw [he,hΦleft]
      dsimp [θ]
      rw [add_sub_cancel_left,mul_div_cancel_left₀ x₀ T.ε_pos.ne']
    exact ⟨by change markedCircleParam.symm (tipPhase T first x₀) ∈ Φ.target
              rw [he]; exact Φ.toPartialEquiv.map_source hΦθ,
      by change x (tipPhase T first x₀) ∈ Ioo (-1/8:ℝ) (1/8); rwa [he₀]⟩
  · intro z hz
    exact Ioo_subset_Icc_self hz.2
  · intro z hz
    have hzB : markedCircleParam.symm z ∈ Φ.target := hz.1
    have a : h+T.ε*x z = Φ.symm (markedCircleParam.symm z) := by
      dsimp [x]
      field_simp [T.ε_pos.ne']
      ring
    have hb : circleParam (h+T.ε*x z) = markedCircleParam.symm z :=
      (congrArg circleParam a).trans ((hΦ (Φ.toPartialEquiv.map_target hzB)).trans
        (Φ.toPartialEquiv.right_inv hzB))
    change markedCircleParam (circleParam (h+T.ε*x z)) = z
    rw [hb,markedCircleParam.apply_symm_apply]

theorem actual_tip_local_strip {G : Set (W U)} {w₀ : W U}
    (C : NativeTipBox U s w₀ G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1/8:ℝ) (1/8))
    (hboundary : ∀ x ∈ tipInterval,
      tipStrip C v first (x,0) = diskBoundaryRead E K (tipPhase T first x)) :
    ∃ B : LocalMarkedStrip E K (C.depth/4), tipPhase T first x₀ ∈ B.angles ∧
      ∃ x : Circle → ℝ, (∀ z ∈ B.angles, x z ∈ tipInterval ∧ tipPhase T first (x z) = z) ∧
        ∀ z ∈ B.angles ×ˢ Icc 0 (C.depth/4), B.read z = tipStrip C v first (x z.1,z.2) :=
  by
    obtain ⟨O,x,hO,hz₀,hx,hxmap,hphase⟩ := tip_local_angle_coordinate T first hx₀
    let g (z : Circle × ℝ) : ℝ × ℝ := (x z.1,z.2)
    let f := tipStrip C v first ∘ g
    let J := O ×ˢ Icc 0 (C.depth/4)
    let Q := tipStripDomain C
    let h (u : ℝ × ℝ) := (tipPhase T first u.1,u.2)
    have hg : ContMDiffOn radialModel 𝓘(ℝ,ℝ × ℝ) ∞ g (Prod.fst ⁻¹' O) :=
      (hx.comp contMDiff_fst.contMDiffOn (fun _ hz => hz)).prodMk_space contMDiff_snd.contMDiffOn
    have hh : ContMDiff 𝓘(ℝ,ℝ × ℝ) radialModel ∞ h := by
      have aux : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) radialModel ∞ h :=
        ((tipPhase_smooth T first).comp contMDiff_fst).prodMk contMDiff_snd
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact aux
    have hmap : MapsTo g J Q := fun _ hz => ⟨hxmap hz.1,hz.2⟩
    have he : EqOn (h ∘ g) id (Prod.fst ⁻¹' O) :=
      fun z hz => Prod.ext (hphase z.1 hz) rfl
    have hSmooth : ContMDiffOn radialModel nativeModel ∞ f J :=
      (tipStrip_smooth C hv first).comp (hg.mono (fun _ hz => hz.1)) hmap
    have hleft := tipStrip_embedding C hv first
    refine ⟨⟨O,hO,f,fun z hz => (hboundary _ (hxmap hz)).trans (congrArg _ (hphase z hz)),
      hSmooth,?_,?_,?_,?_⟩,hz₀,x,fun z hz => ⟨hxmap hz,hphase z hz⟩,fun _ _ => rfl⟩
    · intro z hz
      have hu' := radialDomain_uniqueMDiff (show 0 < C.depth/4 by linarith [C.depth_pos])
        z ⟨mem_univ _,hz.2⟩
      have hn := (hO.preimage continuous_fst).mem_nhds hz.1
      have heJ : J = radialDomain (C.depth/4) ∩ Prod.fst ⁻¹' O := by
        ext w
        exact ⟨fun hw => ⟨⟨mem_univ _,hw.2⟩,hw.1⟩,fun hw => ⟨hw.2,hw.1.2⟩⟩
      have hu : UniqueMDiffWithinAt radialModel J z := heJ ▸ hu'.inter hn
      have hd := (hg.contMDiffAt hn).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_mfderivWithin z (hh.mdifferentiableAt (by simp))
        hd.mdifferentiableWithinAt hu
      have hid : EqOn (h ∘ g) id J := fun w hw => he hw.1
      rw [mfderivWithin_congr_of_mem hid hz,mfderivWithin_id hu] at hc
      have hInject : Injective (mfderivWithin radialModel 𝓘(ℝ,ℝ × ℝ) g J z) :=
        (show LeftInverse _ _ from fun u => (congrArg (fun F => F u) hc).symm).injective
      rw [mfderivWithin_comp z ((tipStrip_smooth C hv first).mdifferentiableOn (by simp) _ (hmap hz))
        hd.mdifferentiableWithinAt hmap hu]
      exact (tipStrip_rank C hv first (hmap hz)).comp hInject
    · intro z hz w hw e
      have ee := hleft.injective (a₁ := ⟨g z,hmap hz⟩) (a₂ := ⟨g w,hmap hw⟩) e
      exact (he hz.1).symm.trans ((congrArg (h ∘ Subtype.val) ee).trans (he hw.1))
    · intro z hz hr
      exact tipStrip_interior C hv first (hmap hz) hr
    · intro z hz _
      exact ⟨1,one_pos,tipStrip_radial_depth_derivative C hv first (hxmap hz)
        ⟨le_rfl,by linarith [C.depth_pos]⟩⟩

theorem left_actual_tip_local_strip :
    ∃ B : LocalMarkedStrip E K (T.leftBox.depth/4), (-1:Circle) ∈ B.angles := by
  obtain ⟨B,hB,_⟩ := actual_tip_local_strip E K T.leftBox T.left_norm true
    (x₀ := 0) (by norm_num) (fun _ hx => left_tip_strip_boundary E K hx)
  exact ⟨B,by simpa [tipPhase,markedCircleParam_zero] using hB⟩

theorem right_actual_tip_local_strip :
    ∃ B : LocalMarkedStrip E K (T.rightBox.depth/4), (1:Circle) ∈ B.angles := by
  obtain ⟨B,hB,_⟩ := actual_tip_local_strip E K T.rightBox T.right_norm false
    (x₀ := 0) (by norm_num) (fun _ hx => right_tip_strip_boundary E K hx)
  have he : tipPhase T false 0 = (1:Circle) := by
    have hs : (if false then (0:ℝ) else 1/2)+T.ε*0 = 1/2 := by simp
    rw [tipPhase,hs,markedCircleParam_half]
  exact ⟨B,he ▸ hB⟩

/-- Two angular chart reads of the same signed strip agree as ambient maps
through their full two-dimensional overlap. -/
theorem same_tip_patch_overlap {G : Set (W U)} {w₀ : W U}
    (C : NativeTipBox U s w₀ G) (v : Euclidean4) (first : Bool)
    {B₁ B₂ : LocalMarkedStrip E K (C.depth/4)} {x₁ x₂ : Circle → ℝ}
    (hx₁ : ∀ z ∈ B₁.angles, x₁ z ∈ tipInterval ∧ tipPhase T first (x₁ z) = z)
    (hx₂ : ∀ z ∈ B₂.angles, x₂ z ∈ tipInterval ∧ tipPhase T first (x₂ z) = z)
    (hB₁ : ∀ z ∈ B₁.angles ×ˢ Icc 0 (C.depth/4), B₁.read z = tipStrip C v first (x₁ z.1,z.2))
    (hB₂ : ∀ z ∈ B₂.angles ×ˢ Icc 0 (C.depth/4), B₂.read z = tipStrip C v first (x₂ z.1,z.2))
    {z : Circle × ℝ} (hz₁ : z ∈ B₁.angles ×ˢ Icc 0 (C.depth/4))
    (hz₂ : z ∈ B₂.angles ×ˢ Icc 0 (C.depth/4)) :
    B₁.read z = B₂.read z := by
  have h := tipPhase_injective T first (hx₁ _ hz₁.1).1 (hx₂ _ hz₂.1).1
    ((hx₁ _ hz₁.1).2.trans (hx₂ _ hz₂.1).2.symm)
  rw [hB₁ z hz₁,hB₂ z hz₂,h]

end Poincare4D.H1.Handle.I3AttachingAnnulus
