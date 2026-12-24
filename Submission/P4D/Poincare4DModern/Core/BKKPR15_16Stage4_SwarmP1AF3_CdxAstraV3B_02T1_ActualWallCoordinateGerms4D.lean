import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_12_SourceLocalWallCenterTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1A2A_Sub25SheetThreshAndGraphPullback4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth wall coordinates on the selected sheet after center transport. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Pull a regular chart back to an arbitrarily small source neighborhood of
a specified cap preimage. Choosing the inverse on this sheet also works
when a second preimage maps to the same ambient point. -/
private theorem cap_source_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (q : StandardHandle) {W : Set Euc4} {F : Euc4 → M} {z₀ : Euc4}
    (hW : IsOpen W) (hz₀ : z₀ ∈ W)
    (hF : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F W)
    (hFbij : ∀ z ∈ W, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hFinj : InjOn F W) (hit : C.disc.extMap (handleToEuc4 q) = F z₀)
    (O : Set Euc4) (hO : IsOpen O) (hq : handleToEuc4 q ∈ O) :
    ∃ (V : Set Euc4) (H : Euc4 → Euc4), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ W ∧
      ContDiffOn ℝ ∞ H V ∧ InjOn H V ∧ MapsTo H V O ∧ H z₀ = handleToEuc4 q ∧
      (∀ z ∈ V, Bijective (fderiv ℝ H z)) ∧
      (∀ z ∈ V, C.disc.extMap (H z) = F z) ∧
      ∃ J : Euc4 → Euc4, ContDiffOn ℝ ∞ J (H '' V) ∧ ∀ z ∈ V, J (H z) = z := by
  obtain ⟨U,hU,hDom,hBij⟩ := C.exists_open_bij_nhds
  have hqU : handleToEuc4 q ∈ U := hDom ⟨q,mem_univ _,rfl⟩
  obtain ⟨B,hB,hqB,hSub,hInj⟩ := exists_open_nhds_injOn_of_bij_fderiv_4d
    (hU.inter hO) C.disc.contMDiff_extMap.contMDiffOn ⟨hqU,hq⟩ (C.bij_fderiv q)
  obtain ⟨g,hOpen,hg,hLeft,hRight⟩ := s31c_exists_open_localInv hB
    C.disc.contMDiff_extMap.contMDiffOn (fun z hz => hBij z (hSub hz).1) hInj
  obtain ⟨f,hFW,hf,hlf,_⟩ := s31c_exists_open_localInv hW hF hFbij hFinj
  let V := W ∩ F ⁻¹' (C.disc.extMap '' B)
  have hV : IsOpen V := hF.continuousOn.isOpen_inter_preimage hW hOpen
  let H := g ∘ F
  have heq (z) (hz : z ∈ V) : C.disc.extMap (H z) = F z := hRight _ hz.2
  have hH : ContDiffOn ℝ ∞ H V :=
    contMDiffOn_iff_contDiffOn.mp (hg.comp (hF.mono inter_subset_left) inter_subset_right)
  refine ⟨V,H,hV,⟨hz₀,⟨_,hqB,hit⟩⟩,inter_subset_left,
    hH, ?_,?_,?_,?_,heq, f ∘ C.disc.extMap, ?_, ?_⟩
  · intro z hz w hw he
    apply hFinj hz.1 hw.1
    rw [← heq z hz, ← heq w hw, he]
  · intro z hz
    obtain ⟨s,hs,he⟩ := hz.2
    change g (F z) ∈ O
    rw [← he,hLeft s hs]
    exact (hSub hs).2
  · change g (F z₀) = _
    rw [← hit,hLeft _ hqB]
  · intro z hz
    let J := f ∘ C.disc.extMap
    have hj : DifferentiableAt ℝ J (H z) := by
      have hm : C.disc.extMap (H z) ∈ F '' W := ⟨z,hz.1,(heq z hz).symm⟩
      have hd : ContDiffAt ℝ ∞ J (H z) := contMDiffAt_iff_contDiffAt.mp
        ((hf.contMDiffAt (hFW.mem_nhds hm)).comp (H z) C.disc.contMDiff_extMap.contMDiffAt)
      exact hd.differentiableAt (by simp)
    have he : J ∘ H =ᶠ[𝓝 z] id := by
      filter_upwards [hV.mem_nhds hz] with w hw
      change f (C.disc.extMap (H w)) = w
      rw [heq w hw,hlf w hw.1]
    have hd : fderiv ℝ (J ∘ H) z = fderiv ℝ id z := he.fderiv_eq
    rw [fderiv_comp z hj ((hH.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)),
      fderiv_id] at hd
    have hi : Injective (fderiv ℝ H z) := by
      intro a b hab
      have he' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hd
      have he'' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hd
      change (fderiv ℝ J (H z)) ((fderiv ℝ H z) a) = a at he'
      change (fderiv ℝ J (H z)) ((fderiv ℝ H z) b) = b at he''
      rw [hab] at he'
      exact he'.symm.trans he''
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ H z).toLinearMap)).mp hi⟩
  · apply contMDiffOn_iff_contDiffOn.mp
    apply hf.comp C.disc.contMDiff_extMap.contMDiffOn
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,(heq z hz).symm⟩
  · intro z hz
    change f (C.disc.extMap (H z)) = z
    rw [heq z hz,hlf z hz.1]

/-- A local regular map through any specified handle point admits an
origin-centered pullback on the same cap, with invertible derivative. -/
theorem cdxAstraV3B_cap_centered_regular_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (q : StandardHandle)
    {F : Euc4 → M} {W : Set Euc4} {z₀ : Euc4} (hW : IsOpen W) (hz : z₀ ∈ W)
    (hF : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F W)
    (hBij₀ : Bijective (fderiv ℝ (chartAt Euc4 (F z₀) ∘ F) z₀))
    (hit : C.disc.extMap (handleToEuc4 q) = F z₀) :
    ∃ (d : ℝ) (A : Euc4 → Euc4), 0 < d ∧ A 0 = 0 ∧
      ContDiffOn ℝ ∞ A (ball 0 d) ∧ Bijective (fderiv ℝ A 0) ∧
      ∀ z ∈ ball 0 d, C.disc.extMap (handleToEuc4 q + A z) = F (z₀ + z) := by
  obtain ⟨B,hB,hzB,hBW,hBijB⟩ := SwarmV5.exists_open_bij_fderiv_mfld hW hF hz hBij₀
  obtain ⟨T,hT,hzT,hTB,hInj⟩ := exists_open_nhds_injOn_of_bij_fderiv_4d hB (hF.mono hBW) hzB hBij₀
  obtain ⟨V,H,hV,hz₀,_,hH,_,_,hCenter,hBij,hEq,_⟩ := cap_source_chart C q hT hzT
    (hF.mono (hTB.trans hBW)) (fun z hz => hBijB z (hTB hz)) hInj hit univ isOpen_univ trivial
  let A : Euc4 → Euc4 := fun z => H (z₀ + z) - handleToEuc4 q
  have hN : (fun z : Euc4 => z₀ + z) ⁻¹' V ∈ 𝓝 (0:Euc4) := by
    apply (hV.preimage (continuous_const.add continuous_id)).mem_nhds
    simpa using hz₀
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hShift : ContDiff ℝ ∞ (fun z : Euc4 => z₀ + z) := contDiff_const.add contDiff_id
  have hAC : ContDiffOn ℝ ∞ A (ball 0 d) :=
    (hH.comp hShift.contDiffOn hball).sub contDiffOn_const
  refine ⟨d,A,hd,by simp only [A,add_zero,hCenter,sub_self],hAC,?_,?_⟩
  · have hdH := ((hH.contDiffAt (hV.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
    have hdH' : HasFDerivAt H (fderiv ℝ H z₀) (z₀ + 0) := by simpa using hdH
    have hD := ((hdH'.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0:Euc4)).const_add z₀)).sub_const
      (handleToEuc4 q)).fderiv
    have : fderiv ℝ A 0 = fderiv ℝ H z₀ := by simpa [A,Function.comp_def] using hD
    rw [this]
    exact hBij _ hz₀
  · intro z hz
    change C.disc.extMap (handleToEuc4 q + (H (z₀ + z) - handleToEuc4 q)) = _
    rw [show handleToEuc4 q + (H (z₀ + z) - handleToEuc4 q) = H (z₀ + z) by abel]
    exact hEq _ (hball hz)

private lemma assigned_offset_angle {α : ℝ} (hα : |α| ≤ 1 / 16) :
    |Real.arcsin (-(8 * α))| ≤ 3 / 4 ∧ Real.sin (Real.arcsin (-(8 * α))) = -(8 * α) := by
  have hx : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα
  have hsin_eq : Real.sin (Real.arcsin (-(8 * α))) = -(8 * α) :=
    Real.sin_arcsin (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  refine ⟨?_, hsin_eq⟩
  have hsin34 : (1 / 2 : ℝ) < Real.sin (3 / 4) := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 4)
    linarith
  have hpi := Real.pi_gt_three
  have hmem_θ : Real.arcsin (-(8 * α)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have h1 : -(3 / 4 : ℝ) ≤ Real.arcsin (-(8 * α)) := by
    by_contra! hlt
    have hlt_s := Real.strictMonoOn_sin hmem_θ ⟨by linarith, by linarith⟩ hlt
    rw [hsin_eq, Real.sin_neg] at hlt_s; linarith [(abs_le.mp hx).1]
  have h2 : Real.arcsin (-(8 * α)) ≤ 3 / 4 := by
    by_contra! hgt
    have hlt_s := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem_θ hgt
    rw [hsin_eq] at hlt_s; linarith [(abs_le.mp hx).2]
  exact abs_le.mpr ⟨h1, h2⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}


/-- Each selected sheet has local source coordinates in which its full map is
the signed wall chart. The exterior collar and retained partner fibers refer
to the same transferred family. The local coordinate map may mix the base
and normal directions. -/
theorem cdxAstraV3B_actual_selected_wall_coordinate_germs
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (θ₀ : S2BPuncIdx Sel → ℝ) :
    let z₀ : Euc4 := WithLp.toLp 2 ![1,0,0,0]
    let wall (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8 * D.num.offset p))) (θ₀ p) (1/8)
    ∃ C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
      (∀ p : S2BPuncIdx Sel, ∀ v : ClosedD2, let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      ∀ p : S2BPuncIdx Sel,
        let q : StandardHandle := (p.2.1,⟨0,mem_closedBall_self zero_le_one⟩)
        ∀ O : Set Euc4, IsOpen O → handleToEuc4 q ∈ O →
          ∃ (V : Set Euc4) (H : Euc4 → Euc4), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ sub24Seal06WallBox ∧
            ContDiffOn ℝ ∞ H V ∧ InjOn H V ∧ MapsTo H V O ∧ H z₀ = handleToEuc4 q ∧
            (∀ z ∈ V, Bijective (fderiv ℝ H z)) ∧
            (∀ z ∈ V, (C p.1).disc.extMap (H z) = wall p z) ∧
            ∃ J : Euc4 → Euc4, ContDiffOn ℝ ∞ J (H '' V) ∧ ∀ z ∈ V, J (H z) = z := by
  intro z₀ wall
  obtain ⟨C,hMove,_,_,hKeep,hCollar,hSmall,hLF,_,_⟩ :=
    cdxSolV3B_actual_sourceLocal_wallCenter_transfers hCorner D θ₀ (fun _ => 1/8)
  refine ⟨C,hKeep,hCollar,hSmall,hLF,?_⟩
  intro p q O hO hq
  obtain ⟨hcd,hbij,hinj,_,_⟩ := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner
    (cdxAstra25_partnerBase Sel p) (θ₀ := θ₀ p) (assigned_offset_angle (D.num.offset_bd p)).1
    (show (1/8 : ℝ) ≠ 0 by norm_num) (by norm_num)
  exact cap_source_chart (C p.1) q sub24Seal06WallBox_isOpen
    (show z₀ ∈ sub24Seal06WallBox by norm_num [z₀,sub24Seal06WallBox]) hcd hbij hinj
    (((C p.1).disc.extMap_eq q).trans (hMove p)) O hO hq

/-- Centered form for compactly supported changes of source coordinates. -/
theorem cdxAstraV3B_actual_centered_wall_germs
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (θ₀ : S2BPuncIdx Sel → ℝ) :
    let z₀ : Euc4 := WithLp.toLp 2 ![1,0,0,0]
    let wall (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8 * D.num.offset p))) (θ₀ p) (1/8)
    ∃ C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
      (∀ p : S2BPuncIdx Sel, ∀ v : ClosedD2, let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      ∀ p : S2BPuncIdx Sel,
        let q : StandardHandle := (p.2.1,⟨0,mem_closedBall_self zero_le_one⟩)
        ∃ (d : ℝ) (A : Euc4 → Euc4), 0 < d ∧ A 0 = 0 ∧
          ContDiffOn ℝ ∞ A (ball 0 d) ∧ Bijective (fderiv ℝ A 0) ∧
          ∀ z ∈ ball 0 d, (C p.1).disc.extMap (handleToEuc4 q + A z) = wall p (z₀ + z) := by
  intro z₀ wall
  obtain ⟨C,hKeep,hCollar,hSmall,hLF,hGerm⟩ :=
    cdxAstraV3B_actual_selected_wall_coordinate_germs hCorner D θ₀
  refine ⟨C,hKeep,hCollar,hSmall,hLF,?_⟩
  intro p q
  obtain ⟨V,H,hV,hz₀,_,hH,_,_,hCenter,hBij,hEq,_⟩ := hGerm p univ isOpen_univ trivial
  let A : Euc4 → Euc4 := fun z => H (z₀ + z) - handleToEuc4 q
  have hN : (fun z : Euc4 => z₀ + z) ⁻¹' V ∈ 𝓝 (0:Euc4) := by
    apply (hV.preimage (continuous_const.add continuous_id)).mem_nhds
    simpa using hz₀
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hShift : ContDiff ℝ ∞ (fun z : Euc4 => z₀ + z) := contDiff_const.add contDiff_id
  have hAC : ContDiffOn ℝ ∞ A (ball 0 d) :=
    (hH.comp hShift.contDiffOn hball).sub contDiffOn_const
  change H z₀ = handleToEuc4 q at hCenter
  refine ⟨d,A,hd,by simp only [A,add_zero,hCenter,sub_self],hAC,?_,?_⟩
  · have hdH := ((hH.contDiffAt (hV.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
    have hdH' : HasFDerivAt H (fderiv ℝ H z₀) (z₀ + 0) := by simpa using hdH
    have hD := ((hdH'.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0:Euc4)).const_add z₀)).sub_const
      (handleToEuc4 q)).fderiv
    have : fderiv ℝ A 0 = fderiv ℝ H z₀ := by simpa [A,Function.comp_def] using hD
    rw [this]
    exact hBij _ hz₀
  · intro z hz
    change (C p.1).disc.extMap (handleToEuc4 q + (H (z₀ + z) - handleToEuc4 q)) = _
    rw [show handleToEuc4 q + (H (z₀ + z) - handleToEuc4 q) = H (z₀ + z) by abel]
    exact hEq _ (hball hz)

#print axioms cdxAstraV3B_cap_centered_regular_germ
#print axioms cdxAstraV3B_actual_centered_wall_germs
#print axioms cdxAstraV3B_actual_selected_wall_coordinate_germs
end Poincare4DModern.Core
