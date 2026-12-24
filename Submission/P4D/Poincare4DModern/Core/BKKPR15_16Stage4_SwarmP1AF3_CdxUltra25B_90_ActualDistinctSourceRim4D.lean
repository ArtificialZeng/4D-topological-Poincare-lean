import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_87_ControlledDistinctDonor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-! On the actual controlled transferred cap, excise a small source disc.
Its retained inner collar admits a full regular annulus of positive
normal width, entirely off the actual Stage-1 body and old cap walls.
This supplies the source-side frame for a relative exterior tube;
the donor receiving annulus is a different frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Annulus
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

private theorem annularSourceRoom (C : SmoothCap4D b) (u : Euc2) {d : ℝ}
    (hd : 0 < d) (hU : ‖u‖ + (3/2)*d < 1) (Z : Set M) (hZcl : IsClosed Z)
    (hInj : InjOn C.disc.core {w : ClosedD2 | d ≤ ‖w.1-u‖ ∧ ‖w.1-u‖ ≤ (3/2)*d})
    (hClear : ∀ w : ClosedD2, d ≤ ‖w.1-u‖ → ‖w.1-u‖ ≤ (3/2)*d → C.disc.core w ∉ Z) :
    ∃ (q : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < q ∧ q ≤ 1/2 ∧
      A.F = C.disc.extMap ∘ affDisc4D u d ∘ scaleV4D q ∧
      A.F '' cdx25B_annulus ⊆ Set.range C.disc.framing ∧
      Disjoint (A.F '' cdx25B_annulus) Z := by
  classical
  let B : Set ClosedD2 := {w | d ≤ ‖w.1-u‖ ∧ ‖w.1-u‖ ≤ (3/2)*d}
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hBcl : IsClosed B := (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
    (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)
  have hBnorm (w : ClosedD2) (hw : w ∈ B) : ‖w.1‖ ≤ ‖u‖ + (3/2)*d := by
    calc
      ‖w.1‖ = ‖(w.1-u)+u‖ := by rw [sub_add_cancel]
      _ ≤ ‖w.1-u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ _ := by linarith [hw.2]
  obtain ⟨q0,hq0,_,hAvoid⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 C.disc hBcl.isCompact hZcl
    (fun w hw => hClear w hw.1 hw.2)
  obtain ⟨r0,q1,hr0,hr01,hq1,hq11,hThin⟩ := C.exists_thinNormal_injOn_punctured_v5 hBcl hInj
  let q := min (1/2) (min q0 q1)
  have hq : 0 < q := lt_min (by norm_num) (lt_min hq0 hq1)
  have hq2 : q ≤ 1/2 := min_le_left _ _
  have hq01 : q ≤ q0 := (min_le_right _ _).trans (min_le_left _ _)
  have hq11' : q ≤ q1 := (min_le_right _ _).trans (min_le_right _ _)
  have hqOne : q ≤ 1 := hq2.trans (by norm_num)
  let a := max r0 (‖u‖ + (3/2)*d)
  have ha0 : 0 < a := hr0.trans_le (le_max_left _ _)
  have ha1 : a < 1 := max_lt hr01 hU
  let J0 := affDisc4D u d
  let J := J0 ∘ scaleV4D q
  have hJ0 (z : Euc4) :
      J0 z = euc2ProdToEuc4 (u+d • (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) := rfl
  have hJ (z : Euc4) :
      J z = euc2ProdToEuc4 (u+d • (euc4ToEuc2Prod z).1,q • (euc4ToEuc2Prod z).2) := by
    change J0 (scaleV4D q z) = _
    rw [hJ0,scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hJcd : ContDiff ℝ ∞ J := (contDiff_affDisc4D u d).comp (contDiff_scaleV4D q)
  have hJbij (z : Euc4) : Function.Bijective (fderiv ℝ J z) := by
    change Function.Bijective (fderiv ℝ (J0 ∘ scaleV4D q) z)
    rw [fderiv_comp z ((contDiff_affDisc4D u d).differentiable (by simp) _)
      ((contDiff_scaleV4D q).differentiable (by simp) _)]
    exact (affDisc4D_bijective_fderiv u hd.ne' _).comp (scaleV4D_bijective_fderiv hq.ne' _)
  have hJ0inj : Injective J0 := (show LeftInverse (affDisc4DInv u d) J0 from
    affDisc4D_leftInv u hd.ne').injective
  let V : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hV : IsOpen V :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hBij (z : Euc4) (hz : z ∈ V) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.le⟩)
    have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    simpa only [hp] using C.bij_fderiv p
  obtain ⟨hW,hFcd,hFbij⟩ := cdx25B2_precomp_regular isOpen_univ hV
    C.disc.contMDiff_extMap.contMDiffOn hBij hJcd.contDiffOn (fun z _ => hJbij z)
  have hPar (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      ∃ p : StandardHandle, J0 z = handleToEuc4 p ∧ p.1 ∈ B ∧ ‖p.1.1‖ < 1 ∧
        J z = euc2ProdToEuc4 (p.1.1,q • p.2.1) := by
    let v := u+d • (euc4ToEuc2Prod z).1
    have hv : ‖v‖ < 1 := (norm_add_le _ _).trans_lt (by
      rw [norm_smul,Real.norm_of_nonneg hd.le]
      nlinarith [mul_le_mul_of_nonneg_left hz.2.1 hd.le])
    let p : StandardHandle :=
      (⟨v,mem_closedBall_zero_iff.mpr hv.le⟩,⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.2⟩)
    have hn : ‖v-u‖ = d * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp [v]
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    refine ⟨p,rfl,⟨?_,?_⟩,hv,hJ z⟩
    · change d ≤ ‖v-u‖
      rw [hn]
      nlinarith [mul_le_mul_of_nonneg_left hz.1 hd.le]
    · change ‖v-u‖ ≤ (3/2)*d
      rw [hn]
      nlinarith [mul_le_mul_of_nonneg_left hz.2.1 hd.le]
  have hDom (z : Euc4) (hz : z ∈ cdx25B_annulus) : z ∈ (Set.univ ∩ J ⁻¹' V) := by
    obtain ⟨p,_,hp,hn,hJp⟩ := hPar z hz
    refine ⟨trivial,?_⟩
    change J z ∈ V
    rw [hJp]
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,q • p.2.1))).1‖ < 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,q • p.2.1))).2‖ < 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg hq.le]
    exact ⟨hn,(mul_le_of_le_one_right hq.le (mem_closedBall_zero_iff.mp p.2.2)).trans_lt
      (hq2.trans_lt (by norm_num))⟩
  let Cq := C.thinNormal hq hqOne ha0 ha1
  have hJThin (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      J0 z ∈ handleToEuc4 '' {p : StandardHandle | p.1 ∈ B} ∧
        Cq.disc.extMap (J0 z) = C.disc.extMap (J z) := by
    obtain ⟨p,hJ0p,hp,_,hJp⟩ := hPar z hz
    refine ⟨⟨p,hp,hJ0p.symm⟩,?_⟩
    rw [hJ0p,hJp]
    exact SwarmV5.r2p_thinNormal_extMap_eq_of_le C hq hqOne ha0 ha1
      ((hBnorm p.1 hp).trans (le_max_right _ _))
  let A : Cdx25B2RegularAnnulus M :=
    ⟨Set.univ ∩ J ⁻¹' V,C.disc.extMap ∘ J,hW,hDom,hFcd,hFbij,by
      intro z hz w hw he
      apply hJ0inj
      exact hThin hq hqOne ha0 ha1 (le_max_left _ _) hq11'
        (hJThin z hz).1 (hJThin w hw).1
        ((hJThin z hz).2.trans (he.trans (hJThin w hw).2.symm))⟩
  have hSub : A.F '' cdx25B_annulus ⊆ C.disc.framing ''
      {p : StandardHandle | p.1 ∈ B ∧ ‖p.2.1‖ ≤ q0} := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,_,hp,_,hJp⟩ := hPar z hz
    have hn : ‖q • p.2.1‖ ≤ q := by
      rw [norm_smul,Real.norm_of_nonneg hq.le]
      exact mul_le_of_le_one_right hq.le (mem_closedBall_zero_iff.mp p.2.2)
    let p' : StandardHandle := (p.1,⟨q • p.2.1,mem_closedBall_zero_iff.mpr (hn.trans hqOne)⟩)
    refine ⟨p',⟨hp,hn.trans hq01⟩,?_⟩
    change C.disc.framing p' = C.disc.extMap (J z)
    rw [hJp]
    exact (C.disc.extMap_eq p').symm
  exact ⟨q,A,hq,hq2,rfl,hSub.trans (image_subset_range _ _),hAvoid.mono_left hSub⟩

end Annulus

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- The actual source hole of a selected distinct crossing has a regular
positive-width annulus entirely in the legal Stage-2 exterior. Its
framings are those of the same cap transferred to the marked pole.
The annulus is not a substitute for the as-yet-missing connecting tube. -/
theorem cdxUltra25B_actual_distinct_transfer_source_rim
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (Sel : Extra05EPunctureSelection G) (x : I) (u : Sel.P x)
    (hxy : x ≠ (Sel.partner x u).1)
    (z : ClosedD2)
    (hr : ∀ i, (S1.δ (Sel.partner x u).1.1).1 i ≤
      ‖z.1 - (S1.C (Sel.partner x u).1.1).u i‖)
    (hoff : (Qv.Q.S.whitney (Sel.partner x u).1.1).core z ≠ Qv.Q.q (Sel.partner x u).1.1) :
    let y := (Sel.partner x u).1
    let e := (Qv.Q.S.whitney y.1).core z
    ∃ (C : SmoothCap4D (s2bParBdry x)) (d q : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < d ∧ 0 < q ∧ q ≤ 1/2 ∧ ball u.1.1 ((3/2)*d) ⊆ OpenD2 ∧
      C.disc.core u.1 = e ∧
      (∀ w : ClosedD2, d ≤ ‖w.1-u.1.1‖ → C.disc.core w = (G.C x).disc.core w) ∧
      A.F = C.disc.extMap ∘ affDisc4D u.1.1 d ∘ scaleV4D q ∧
      A.F '' cdx25B_annulus ⊆ Set.range C.disc.framing ∧
      Disjoint (A.F '' cdx25B_annulus) (s2bZopen Qv S1 ∪ s2bZcore sep x) ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C.disc.framing) ∧
      Set.range C.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} := by
  intro y e
  obtain ⟨δ,ε,hδ,hε,_,hLocal⟩ := disc_framing_uniform_local_inj_v3 (G.C x).disc
  have hu : ‖u.1.1‖ < 1 := (Sel.P_lt_rcol x u.1 u.2).trans (G.hr_col x).2
  let d := min (δ/8) ((1-‖u.1.1‖)/4)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have hdδ : d ≤ δ/8 := min_le_left _ _
  have hdU : d ≤ (1-‖u.1.1‖)/4 := min_le_right _ _
  have hU : ‖u.1.1‖ + (3/2)*d < 1 := by linarith
  have hBall : ball u.1.1 ((3/2)*d) ⊆ OpenD2 := by
    intro p hp
    rw [mem_ball_zero_iff]
    have hp' := mem_ball.mp hp
    rw [dist_eq_norm] at hp'
    calc
      ‖p‖ = ‖(p-u.1.1)+u.1.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖p-u.1.1‖ + ‖u.1.1‖ := norm_add_le _ _
      _ < 1 := by linarith
  obtain ⟨C,hSmall,hMarked,hOut,_,_,_,hTarget,_,_⟩ :=
    cdxUltra25B_controlled_localized_distinct_hit_to_retained_point Sel x u hxy d hd z hr hoff
  let Z := s2bZopen Qv S1 ∪ s2bZcore sep x
  have hZcl : IsClosed Z :=
    (((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull) |>.union
        ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
          (s2b_isClosed_iUnion_MA1_exactDualCore sep))
  have hInj : InjOn C.disc.core {w : ClosedD2 | d ≤ ‖w.1-u.1.1‖ ∧ ‖w.1-u.1.1‖ ≤ (3/2)*d} := by
    intro p hp w hw he
    by_contra hne
    have hdist : ‖p.1-w.1‖ < δ := by
      calc
        ‖p.1-w.1‖ = ‖(p.1-u.1.1)+(u.1.1-w.1)‖ := by congr 1; abel
        _ ≤ ‖p.1-u.1.1‖ + ‖u.1.1-w.1‖ := norm_add_le _ _
        _ < δ := by rw [norm_sub_rev u.1.1 w.1]; linarith [hp.2,hw.2]
    rw [hOut p hp.1,hOut w hw.1] at he
    exact hLocal p w 0 0 hdist (by simpa using hε) (by simpa using hε) (Or.inl hne)
      (((G.C x).disc.extMap_eq (p,⟨0,mem_closedBall_self zero_le_one⟩)).trans
        (he.trans ((G.C x).disc.extMap_eq (w,⟨0,mem_closedBall_self zero_le_one⟩)).symm))
  have hClear (w : ClosedD2) (hlo : d ≤ ‖w.1-u.1.1‖) (hhi : ‖w.1-u.1.1‖ ≤ (3/2)*d) :
      C.disc.core w ∉ Z := by
    rw [hOut w hlo]
    have hw : (w : Euc2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      calc
        ‖w.1‖ = ‖(w.1-u.1.1)+u.1.1‖ := by rw [sub_add_cancel]
        _ ≤ ‖w.1-u.1.1‖ + ‖u.1.1‖ := norm_add_le _ _
        _ < 1 := by linarith
    rintro (h|h)
    · exact G.open_disj x w hw h
    · exact disjoint_left.mp (G.core_disj x) ⟨w,rfl⟩ h
  obtain ⟨q,A,hq,hq2,hF,hSub,hA⟩ :=
    annularSourceRoom C u.1.1 hd hU Z hZcl hInj hClear
  exact ⟨C,d,q,A,hd,hq,hq2,hBall,hMarked,hOut,hF,hSub,hA,hSmall,hTarget⟩

end Actual
#print axioms cdxUltra25B_actual_distinct_transfer_source_rim
end Poincare4DModern.Core
