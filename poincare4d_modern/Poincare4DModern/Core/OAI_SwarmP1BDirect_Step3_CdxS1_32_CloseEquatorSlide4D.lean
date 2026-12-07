import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_31_PuncturedMeridianTransfer4D

/-! Arbitrary-input equator slide preserving the complete Stage-2 dual-sphere packet. -/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

theorem cdxS1_open_meridian_image
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b) :
    IsOpen (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 ∧ ‖(p.2 : Euc2)‖ < 1}) := by
  let U : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUo : IsOpen U := (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have he : C.disc.extMap '' U =
      C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 ∧ ‖(p.2 : Euc2)‖ < 1} := by
    ext y; constructor
    · rintro ⟨z,hz,rfl⟩
      let p : StandardHandle := (⟨_,mem_closedBall_zero_iff.mpr hz.1.le⟩,⟨_,mem_closedBall_zero_iff.mpr hz.2.le⟩)
      exact ⟨p,⟨hz.1,hz.2⟩,by rw [← C.disc.extMap_eq]; congr 1; exact euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨handleToEuc4 p,by simpa [U,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using hp,C.disc.extMap_eq p⟩
  rw [← he]
  refine isOpen_image_of_contMDiffOn_bijective_fderiv hUo C.disc.contMDiff_extMap.contMDiffOn
    (fun z hz => ?_) hUo Subset.rfl
  let p : StandardHandle := (⟨_,mem_closedBall_zero_iff.mpr hz.1.le⟩,⟨_,mem_closedBall_zero_iff.mpr hz.2.le⟩)
  have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  rw [← hp]; exact C.bij_fderiv p

/-- Close the local equator slide by first thinning the planar patch,
then joining the full exterior annulus to the balanced complement. -/
theorem cdxS1_equator_slide_local
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i) {Z : Set M}
    (hZ : IsClosed Z) (hF : Disjoint (range S.F_patch.core) Z) :
    ∃ R : P1BStep3Stage2DualSphere T6 dec i,
      R.closedCarrier ⊆ S.closedCarrier ∧ R.mvfClosedCarrier ⊆ S.mvfClosedCarrier ∧
      Disjoint R.mvfClosedCarrier Z := by
  classical
  obtain ⟨Q,_,_,_,_,_,_,_,hQC,hQM,hQF⟩ := p1bStep3_uniEng_stage2DualSphere_thinFpatch S hZ hF
  obtain ⟨τ,ρ,hτ,hτ4,hρ,hρ2,hSmall,hAnn⟩ := cdxS1_meridian_slide_fit Q hZ
    (hQF.mono_left Q.F_patch.range_core_subset)
  obtain ⟨b,C,E,hCe,hEe,hCf,hiC,hCr,hEr,hDisj,hSign,hFin,hNt,hBal,hb⟩ :=
    cdxS1_normal_shrink_pair P.orient Q.M0 Q.Δ0 Q.M0_inj Q.Δ_open_disj_M Q.Δ_sign Q.Δ_fin Q.Δ_nt hρ
      (by linarith)
  have hτ1 : |τ| ≤ 1 := by rw [abs_of_pos hτ]; linarith
  obtain ⟨b',H,hHe,hHf,hiH,hHr⟩ := cdxS1_embedded_subcap C hiC (s:=τ) (t:=(-(1/2)))
    hτ1 (by norm_num) hτ.ne' (by norm_num)
  let sh := cdxS1_scaleHandle τ (-ρ/2) hτ1 (by rw [abs_of_neg (by linarith : -ρ/2 < 0)]; linarith)
  have hHfr (p : StandardHandle) : H.disc.framing p = Q.M0.disc.framing (sh p) := by
    rw [hHf,hCf]
    congr 1
    apply Prod.ext <;> apply Subtype.ext
    · simp [sh,cdxS1_scaleHandle]
    · change ρ • ((-(1/2) : ℝ) • p.2.1) = (-ρ/2) • p.2.1
      rw [smul_smul]
      congr 1
      ring
  have hSh1 (p : StandardHandle) : ‖((sh p).1 : Euc2)‖ = τ * ‖(p.1 : Euc2)‖ := by
    change ‖τ • p.1.1‖ = _
    rw [norm_smul,Real.norm_of_nonneg hτ.le]
  have hSh2 (p : StandardHandle) : ‖((sh p).2 : Euc2)‖ = ρ / 2 * ‖(p.2 : Euc2)‖ := by
    change ‖(-ρ/2) • p.2.1‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith : -ρ/2 < 0)]
    ring
  have hHrange : range H.disc.framing ⊆ range Q.M0.disc.framing := hHr.trans hCr
  have hHz : Disjoint (range H.disc.framing) Z := by
    refine hSmall.mono_left ?_
    rintro _ ⟨p,rfl⟩
    rw [hHfr]
    refine ⟨sh p,⟨?_,?_⟩,rfl⟩
    · rw [hSh1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    · rw [hSh2]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  have hHcol : Disjoint (H.disc.framing '' {p : StandardHandle | 2/3 ≤ ‖(p.1:Euc2)‖})
      T6.baseCarrier := by
    refine hAnn.mono_left ?_
    rintro _ ⟨p,hp,rfl⟩
    rw [hHfr]
    refine ⟨sh p,⟨?_,?_⟩,rfl⟩
    · rw [hSh1]; change 2/3 ≤ ‖(p.1:Euc2)‖ at hp; nlinarith
    · rw [hSh2]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  have hHopen : range H.disc.framing ⊆ Q.M0.disc.framing '' {p : StandardHandle | (p.1:Euc2) ∈ OpenD2} := by
    rintro _ ⟨p,rfl⟩
    rw [hHfr]
    refine ⟨sh p,mem_ball_zero_iff.mpr ?_,rfl⟩
    rw [hSh1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2,norm_nonneg p.1.1]
  let V := Q.V_seam \ range H.disc.framing
  have hVo : IsOpen V := Q.V_seam_open.sdiff (isCompact_range H.disc.framing.continuous).isClosed
  have hbV : range b.map ⊆ V := by
    intro x hx
    exact ⟨Q.V_seam_bdy (hb hx),fun hy => disjoint_left.mp Q.M0.open_disj_bdy (hHopen hy) (hb hx)⟩
  have hCAnn : Disjoint (C.disc.framing '' {p : StandardHandle | τ ≤ ‖(p.1 : Euc2)‖}) T6.baseCarrier := by
    refine hAnn.mono_left ?_
    rintro _ ⟨p,hp,rfl⟩
    rw [hCf]
    refine ⟨_,⟨?_,?_⟩,rfl⟩
    · change τ ≤ ‖(p.1 : Euc2)‖ at hp
      simp [cdxS1_scaleHandle]; linarith
    · simp [cdxS1_scaleHandle,norm_smul,Real.norm_of_nonneg hρ.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  obtain ⟨E',hEsub,hEB,hEdisj,hES,hEF,hEN,hEBal⟩ := cdxS1_transfer_punctured_meridian P.orient C E H hiC
    hτ hτ4 hHf hDisj hSign hFin hNt (hBal.trans Q.Δ_bal) V T6.baseCarrier hVo hbV
      (Q.V_seam_cl_obs.mono_left (sdiff_subset.trans subset_closure)) disjoint_sdiff_self_left
      (Q.Δ_clV_disj_base.mono_left (sdiff_subset.trans (subset_closure.trans subset_union_right)))
      (Q.Δ_clV_disj_base.mono_left (hEr.trans subset_union_left)) hCAnn
  -- The new seam lies in the interior of the original meridian box.
  let O := Q.M0.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 ∧ ‖(p.2 : Euc2)‖ < 1}
    \ (T6.baseCarrier ∪ Z ∪ OG.obstacleWExt)
  have hOo : IsOpen O := (cdxS1_open_meridian_image Q.M0).sdiff
    ((T6.isCompact_baseCarrier.isClosed.union hZ).union OG.isClosed_obstacleWExt)
  have hbH : range b'.map ⊆ range H.disc.framing := by
    rintro _ ⟨p,rfl⟩; exact ⟨p.1,H.disc.agrees_boundary p⟩
  have hbO : range b'.map ⊆ O := by
    rintro _ ⟨p,rfl⟩
    rw [← H.disc.agrees_boundary p,hHfr]
    refine ⟨⟨sh p.1,⟨?_,?_⟩,rfl⟩,?_⟩
    · rw [hSh1,mem_sphere_zero_iff_norm.mp p.2,mul_one]; linarith
    · rw [hSh2]; nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]
    · rw [mem_union,mem_union,not_or,not_or]
      refine ⟨⟨?_,?_⟩,?_⟩
      · exact disjoint_left.mp hHcol
          ⟨p.1,by change 2/3 ≤ ‖(p.1.1:Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num,
            (hHfr p.1)⟩
      · exact disjoint_left.mp hHz ⟨p.1,hHfr p.1⟩
      · exact disjoint_left.mp H.disc.disjoint_K ⟨p.1,hHfr p.1⟩
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨V',hV'o,hV'b,hV'cl,hV'c⟩ := exists_open_between_and_isCompact_closure
    (isCompact_range b'.isEmbedding.continuous) hOo hbO
  have hV'sub : closure V' ⊆ range Q.M0.disc.framing :=
    hV'cl.trans (sdiff_subset.trans (image_subset_range _ _))
  have hV'B : Disjoint (closure V') T6.baseCarrier :=
    disjoint_left.mpr fun _ hx hb => (hV'cl hx).2 (Or.inl (Or.inl hb))
  have hV'Z : Disjoint (closure V') Z :=
    disjoint_left.mpr fun _ hx hz => (hV'cl hx).2 (Or.inl (Or.inr hz))
  have hV'K : Disjoint (closure V') OG.obstacleWExt :=
    disjoint_left.mpr fun _ hx hk => (hV'cl hx).2 (Or.inr hk)
  have hCoreMap : discCoreMap4D H.disc = fun u : Euc2 => discCoreMap4D Q.M0.disc (τ • u) := by
    funext u
    unfold discCoreMap4D
    rw [hHe,Function.comp_apply,cdxS1_scaleBox,euc4ToEuc2Prod_euc2ProdToEuc4,smul_zero,
      hCe,scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4,smul_zero]
  let R : P1BStep3Stage2DualSphere T6 dec i := {
    Q with
    b_m := b'
    M0 := H
    Δ0 := E'
    V_seam := V'
    M_clV_sub_W := (union_subset hHrange hV'sub).trans (subset_union_left.trans Q.M_clV_sub_W)
    V_seam_open := hV'o
    V_seam_bdy := hV'b
    V_seam_cpt_cl := hV'c
    V_seam_cl_obs := hV'K
    M0_inj := hiH
    Δ_open_disj_M := hEdisj.mono_right (image_subset_range _ _)
    Δ_sign := hES
    Δ_fin := hEF
    Δ_nt := hEN
    Δ_bal := hEBal
    Δ_obs := E'.disc.disjoint_K
    Δ_clV_disj_base := hEB.union_left hV'B
    M_col_disj_base := hHcol
    M_hit_eq := by
      rw [hCoreMap]
      simpa only [smul_zero] using Q.M_hit_eq
    M_hit_transv := by
      rw [hCoreMap]
      have hd : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D Q.F_patch Q.x_end) ∘
          discCoreMap4D Q.M0.disc) 0 := by
        have hm : ContMDiffAt (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (discCoreMap4D Q.M0.disc) 0 :=
          Q.M0.disc.contMDiff_extMap.contMDiffAt.comp _
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
        have hsrc : discCoreMap4D Q.M0.disc 0 ∈ (chartAt Euc4 (discCoreMap4D Q.F_patch Q.x_end)).source := by
          rw [Q.M_hit_eq]
          exact mem_chart_source Euc4 _
        have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
            (chartAt Euc4 (discCoreMap4D Q.F_patch Q.x_end)) (discCoreMap4D Q.M0.disc 0) :=
          (contMDiffOn_chart (I := 𝓘(ℝ,Euc4)) (x := discCoreMap4D Q.F_patch Q.x_end)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds hsrc)
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hm)).differentiableAt (by simp)
      change manifoldTransverseSign4D P.orient (discCoreMap4D Q.F_patch)
        (discCoreMap4D Q.M0.disc ∘ fun u : Euc2 => τ • u) Q.x_end 0 ≠ 0
      rw [manifoldTransverseSign4D_comp_diffeo_right P.orient (α := discCoreMap4D Q.F_patch) (β := discCoreMap4D Q.M0.disc) (h := fun u : Euc2 => τ • u) (x := Q.x_end) (y := 0) (by simpa only [smul_zero] using hd)
        ((hasFDerivAt_id (0:Euc2)).const_smul τ).differentiableAt
        (det_fderiv_smul_pos hτ.ne' 0).ne',
        ite_eq_left (det_fderiv_smul_pos hτ.ne' 0),one_mul,smul_zero]
      exact Q.M_hit_transv
    M_hit_uniq := fun w u he => by
      let w' : ClosedD2 := ⟨τ • w.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg hτ.le]; nlinarith [mem_closedBall_zero_iff.mp w.2])⟩
      have he' : Q.M0.disc.core w' = Q.F_patch.core u := by
        rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core] at he
        rw [hCoreMap] at he
        rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core]
        exact he
      obtain ⟨hw,hu⟩ := Q.M_hit_uniq w' u he'
      exact ⟨smul_right_injective Euc2 hτ.ne' (show τ • w.1 = τ • (0:Euc2) by simpa [w'] using hw),hu⟩
    M_base_loc := fun p hp => by rw [hHfr] at hp ⊢; exact Q.M_base_loc _ hp }
  have hRv : R.mvfClosedCarrier ⊆ Q.mvfClosedCarrier :=
    union_subset_union_left _ (union_subset hHrange hV'sub |>.trans subset_union_left)
  have hRcar : R.closedCarrier ⊆ Q.closedCarrier := by
    unfold P1BStep3Stage2DualSphere.closedCarrier
    change range E'.disc.framing ∪ range H.disc.framing ∪ closure V' ∪ range Q.F_patch.framing ⊆ _
    have hE' : range E'.disc.framing ⊆ range Q.Δ0.disc.framing ∪ range Q.M0.disc.framing ∪ closure Q.V_seam :=
      hEsub.trans (union_subset_union (union_subset_union hEr hCr) (sdiff_subset.trans subset_closure))
    exact union_subset_union_left _ (union_subset (union_subset hE'
      (hHrange.trans (subset_union_right.trans subset_union_left))) (hV'sub.trans (subset_union_right.trans subset_union_left)))
  refine ⟨R,hRcar.trans hQC,hRv.trans hQM,?_⟩
  exact (hHz.union_left hV'Z).union_left hQF

theorem cdxS1_equatorSlide_uncond : CdxS1EquatorSlide := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 k T6 dec i S Z hZ hF
  exact cdxS1_equator_slide_local S hZ hF

theorem cdxS1_guardedParentThinning_uncond : CdxS1GuardedParentThinning :=
  cdxS1_guardedParentThinning_of_equatorSlide cdxS1_equatorSlide_uncond

theorem cdxS1_piece1Rich_of_readyEnv_only (hEnv : CdxUltra3AGraftEnvOfReady) :
    P1BStep3P181S3_S1_Piece1Rich :=
  cdxS1_piece1Rich_of_guarded_kernels cdxS1_guardedParentThinning_uncond hEnv

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_equator_slide_local
#print axioms Poincare4DModern.Core.cdxS1_equatorSlide_uncond
#print axioms Poincare4DModern.Core.cdxS1_guardedParentThinning_uncond
#print axioms Poincare4DModern.Core.cdxS1_piece1Rich_of_readyEnv_only
