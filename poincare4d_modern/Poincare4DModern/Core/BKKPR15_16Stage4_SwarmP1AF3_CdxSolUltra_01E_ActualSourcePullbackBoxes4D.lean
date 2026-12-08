import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

/-!
The actual selected-point transfers yield source-to-wall coordinate
pullbacks on small base/normal product boxes. Their full derivative is
bijective, and membership in the actual B wall is detected by the two
wall coordinates. The pullback may mix source base and normal variables;
this is not an affine core patch or a fiber-invariance theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pullback
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {L : Set M} {b : FramedDiskBoundary M L}

/-- A source pullback on an arbitrarily small neighborhood of a
specified preimage, with no assumption of global injectivity of the
cap. The source map is regular and the wall inverse is smooth. -/
theorem cdxSolUltra_sourcePullback_box_of_hit
    (C : SmoothCap4D b) (q : StandardHandle)
    {W : Set Euc4} {F : Euc4 → M} {w : Euc4}
    (hW : IsOpen W) (hw : w ∈ W)
    (hF : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F W)
    (hFbij : ∀ z ∈ W, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hFinj : InjOn F W)
    (hit : C.disc.extMap (handleToEuc4 q) = F w)
    (O : Set Euc4) (hO : IsOpen O) (hq : handleToEuc4 q ∈ O) :
    ∃ (d : ℝ) (J : Euc4 → Euc4), 0 < d ∧
      let U := ball (handleToEuc4 q) d
      U ⊆ O ∧ ContDiffOn ℝ ∞ J U ∧ InjOn J U ∧ MapsTo J U W ∧
      (∀ z ∈ U, Bijective (fderiv ℝ J z)) ∧ J (handleToEuc4 q) = w ∧
      (∀ z ∈ U, F (J z) = C.disc.extMap z) := by
  obtain ⟨invF,hImg,hInv,hLeft,hRight⟩ := s31c_exists_open_localInv hW hF hFbij hFinj
  have hMap (m) (hm : m ∈ F '' W) : invF m ∈ W := by
    obtain ⟨z,hz,rfl⟩ := hm
    rwa [hLeft z hz]
  obtain ⟨V,hV,hVdom,hVbij⟩ := C.exists_open_bij_nhds
  have hcV : handleToEuc4 q ∈ V := hVdom ⟨q,mem_univ _,rfl⟩
  obtain ⟨B,hB,hqB,hBsub,hBinj⟩ := exists_open_nhds_injOn_of_bij_fderiv_4d
    (hV.inter hO) C.disc.contMDiff_extMap.contMDiffOn ⟨hcV,hq⟩ (C.bij_fderiv q)
  let X := B ∩ C.disc.extMap ⁻¹' (F '' W)
  have hX : IsOpen X := hB.inter (hImg.preimage C.disc.contMDiff_extMap.continuous)
  have hqX : handleToEuc4 q ∈ X := ⟨hqB,⟨w,hw,hit.symm⟩⟩
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hX _ hqX
  let U := ball (handleToEuc4 q) d
  let J := invF ∘ C.disc.extMap
  have hMaps (z) (hz : z ∈ U) : J z ∈ W := hMap _ (hsub hz).2
  have hEq (z) (hz : z ∈ U) : F (J z) = C.disc.extMap z := hRight _ (hsub hz).2
  have hcd : ContDiffOn ℝ ∞ J U := contMDiffOn_iff_contDiffOn.mp
    (hInv.comp C.disc.contMDiff_extMap.contMDiffOn (fun _ hz => (hsub hz).2))
  have hbij : ∀ z ∈ U, Bijective (fderiv ℝ J z) := by
    intro z hz
    let e := chartAt Euc4 (C.disc.extMap z)
    have hg : DifferentiableAt ℝ J z :=
      (hcd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hf : DifferentiableAt ℝ (e ∘ F) (J z) := by
      have he : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (F (J z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (C.disc.extMap z))
          (by rw [hEq z hz]; exact mem_chart_source Euc4 (C.disc.extMap z))
      exact (contMDiffAt_iff_contDiffAt.mp
        (he.comp (J z) (hF.contMDiffAt (hW.mem_nhds (hMaps z hz))))).differentiableAt (by simp)
    have hEv : ((e ∘ F) ∘ J) =ᶠ[𝓝 z] (e ∘ C.disc.extMap) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun t ht => congrArg e (hEq t ht))
    have hfd : (fderiv ℝ (e ∘ F) (J z)).comp (fderiv ℝ J z) =
        fderiv ℝ (e ∘ C.disc.extMap) z := by
      rw [← fderiv_comp z hf hg]
      exact hEv.fderiv_eq
    have hi : Injective (fderiv ℝ J z) := by
      intro a b he
      apply (hVbij z (hBsub (hsub hz).1).1).1
      change (fderiv ℝ (e ∘ C.disc.extMap) z) a = (fderiv ℝ (e ∘ C.disc.extMap) z) b
      rw [← hfd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he]
    exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨d,J,hd,(fun _ hz => (hBsub (hsub hz).1).2),hcd,?_,hMaps,hbij,?_,hEq⟩
  · intro a ha b hb he
    apply hBinj (hsub ha).1 (hsub hb).1
    rw [← hEq a ha,← hEq b hb,he]
  · change invF (C.disc.extMap (handleToEuc4 q)) = w
    rw [hit,hLeft w hw]
end Pullback

section Actual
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

open private assigned_offset_angle from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

/-- The source-to-wall pullback at every original selected hit, on a
positive-width closed normal box. This yields the exact pullback test
for the literal full B wall but permits the pullback to mix normal
and base coordinates. Each source box can be required to be inside
an arbitrary prescribed open source neighborhood. -/
theorem cdxSolUltra_actual_selected_wall_sourcePullbackBoxes
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (θ₀ : S2BPuncIdx Sel → ℝ) :
    let w₀ : Euc4 := WithLp.toLp 2 ![1,0,0,0]
    let θ (p : S2BPuncIdx Sel) := Real.arcsin (-(8 * D.num.offset p))
    let wall (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (θ p) (θ₀ p) (1/8)
    ∃ C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
      (∀ p : S2BPuncIdx Sel, ∀ v : ClosedD2, let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      ∀ p : S2BPuncIdx Sel,
        let c := p.2.1.1
        let z₀ := euc2ProdToEuc4 (c,0)
        ∀ O : Set Euc4, IsOpen O → z₀ ∈ O →
          ∃ (a s : ℝ) (J : Euc4 → Euc4), 0 < a ∧ 0 < s ∧ s ≤ 1 ∧
            let U := {z : Euc4 | ‖euc4FstCLM z - c‖ < 2*a ∧ ‖euc4SndCLM z‖ < 2*s}
            U ⊆ O ∧ ContDiffOn ℝ ∞ J U ∧ InjOn J U ∧ MapsTo J U sub24Seal06WallBox ∧
            (∀ z ∈ U, Bijective (fderiv ℝ J z)) ∧ J z₀ = w₀ ∧
            (∀ z ∈ U, wall p (J z) = (C p.1).disc.extMap z) ∧
            (∀ u ∈ closedBall c a, ∀ v : ClosedD2,
              let z := euc2ProdToEuc4 (u,s • v.1)
              (C p.1).disc.extMap z ∈ v6StepDKbB Qv ↔
                (J z) 0 = 1 ∧ (J z) 1 ^ 2 + Real.sin (θ p) ^ 2 ≤ 1) := by
  intro w₀ θ wall
  obtain ⟨C,hMove,_,_,hKeep,hCollar,hSmall,hLF,_,_⟩ :=
    cdxSolV3B_actual_sourceLocal_wallCenter_transfers hCorner D θ₀ (fun _ => 1/8)
  refine ⟨C,hKeep,hCollar,hSmall,hLF,?_⟩
  intro p c z₀ O hO hzO
  let q : StandardHandle := (p.2.1,⟨0,mem_closedBall_self zero_le_one⟩)
  have hq : handleToEuc4 q = z₀ := rfl
  obtain ⟨hcd,hbij,hinj,_,hWall⟩ := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner
    (cdxAstra25_partnerBase Sel p) (θ₀ := θ₀ p) (assigned_offset_angle (D.num.offset_bd p)).1
    (show (1/8 : ℝ) ≠ 0 by norm_num) (by norm_num)
  let W := sub24Seal06WallBox ∩ {z : Euc4 | ‖euc4SndCLM z‖ < 1}
  have hW : IsOpen W := sub24Seal06WallBox_isOpen.inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hwW : w₀ ∈ W := by
    refine ⟨by norm_num [w₀,sub24Seal06WallBox], ?_⟩
    have he : euc4SndCLM w₀ = 0 := by ext i; fin_cases i <;> rfl
    change ‖euc4SndCLM w₀‖ < 1; rw [he,norm_zero]; norm_num
  obtain ⟨d,J,hd,hsub,hJcd,hJinj,hJmap,hJbij,hJ0,hJeq⟩ := cdxSolUltra_sourcePullback_box_of_hit
    (C p.1) q hW hwW (hcd.mono inter_subset_left) (fun _ hz => hbij _ hz.1) (hinj.mono inter_subset_left)
    (((C p.1).disc.extMap_eq q).trans (hMove p)) O hO (hq ▸ hzO)
  rw [hq] at hsub hJcd hJinj hJmap hJbij hJ0 hJeq
  let a := min (d/8) (1/8)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  let U := {z : Euc4 | ‖euc4FstCLM z - c‖ < 2*a ∧ ‖euc4SndCLM z‖ < 2*a}
  have hU : U ⊆ ball z₀ d := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    have he : z - z₀ = euc2ProdToEuc4 (euc4FstCLM z-c,euc4SndCLM z) := by
      ext i; fin_cases i
      · rfl
      · rfl
      · change z 2 - 0 = z 2; exact sub_zero _
      · change z 3 - 0 = z 3; exact sub_zero _
    rw [he]
    have hsq : ‖euc2ProdToEuc4 (euc4FstCLM z-c,euc4SndCLM z)‖ ^ 2 =
        ‖euc4FstCLM z-c‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four,Fin.sum_univ_two,Fin.sum_univ_two]
      simp [euc2ProdToEuc4]; ring
    have h1 := hz.1
    have h2 := hz.2
    have ha8 : a ≤ d/8 := min_le_left ..
    have hle : ‖euc2ProdToEuc4 (euc4FstCLM z-c,euc4SndCLM z)‖ ≤
        ‖euc4FstCLM z-c‖ + ‖euc4SndCLM z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hsq]
      nlinarith only [mul_nonneg (norm_nonneg (euc4FstCLM z-c)) (norm_nonneg (euc4SndCLM z))]
    linarith
  refine ⟨a,a,J,ha,ha,(min_le_right ..).trans (by norm_num),hU.trans hsub,hJcd.mono hU,hJinj.mono hU,
    (fun z hz => (hJmap (hU hz)).1), (fun z hz => hJbij z (hU hz)),hJ0,
    (fun z hz => hJeq z (hU hz)), ?_⟩
  intro u hu v z
  have hzU : z ∈ U := by
    have hfst : euc4FstCLM z = u := congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u,a • v.1))
    have hsnd : euc4SndCLM z = a • v.1 := congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u,a • v.1))
    change ‖euc4FstCLM z-c‖ < 2*a ∧ ‖euc4SndCLM z‖ < 2*a
    rw [hfst,hsnd,norm_smul,Real.norm_of_nonneg ha.le]
    have hu' : ‖u-c‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm] using hu
    exact ⟨by linarith, by nlinarith [mem_closedBall_zero_iff.mp v.2]⟩
  have hJ := hJmap (hU hzU)
  let n : ClosedD2 := ⟨euc4SndCLM (J z),mem_closedBall_zero_iff.mpr hJ.2.le⟩
  have hj : J z = WithLp.toLp 2 ![(J z) 0,(J z) 1,n.1 0,n.1 1] := by ext i; fin_cases i <;> rfl
  rw [← hJeq z (hU hzU)]
  change wall p (J z) ∈ v6StepDKbB Qv ↔ _
  conv_lhs => rw [hj]
  exact hWall ((J z) 0) ((J z) 1) n hJ.1.1 hJ.1.2.1.le hJ.1.2.2.1.le
end Actual

#print axioms cdxSolUltra_sourcePullback_box_of_hit
#print axioms cdxSolUltra_actual_selected_wall_sourcePullbackBoxes
end Poincare4DModern.Core
