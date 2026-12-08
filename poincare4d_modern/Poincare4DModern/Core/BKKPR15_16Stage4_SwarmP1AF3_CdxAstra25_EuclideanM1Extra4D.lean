import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanM1Pre4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanContractionHits4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanTubedCaps4D

/-! All four extra M1 clearances and diagonal body avoidance for the same first-piping and contraction data. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {η_fill : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
  (FQ : SwarmV5FineStage3QNF η_fill P A) (T : SwarmW09CUnifiedFourTubing FQ.Q)

theorem cdxAstra25_tubingExtra (hF_disj_body : ∀ i k, Disjoint (Set.range (FQ.Q.B.S3.S.F' i).framing)
      (FQ.Q.B.S3.pkg.lift k).model.toThickened.thickening) :
    let fb := cdxAstra25_tubingBase FQ T
    let pre := cdxAstra25_tubingPre FQ T
    (∀ (k : fb.B.S3.S.κ) (b : Bool), Disjoint
      ((if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ''
        {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2})
      (fb.B.S3.pkg.lift k).model.toThickened.thickening) ∧ Nonempty (SwarmW09CFinalM1Extra fb pre) := by
  classical
  intro fb pre
  let QNF := FQ.Q
  let B := QNF.B
  let S3 := B.S3
  let S := S3.S
  let pkg := S3.pkg
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  let C_par : S.κ → SmoothChart4D M K := fun k => swarmW09CSymChart35 (pkg.CC.chart k).chart
  have hR_par := pre.hR_par
  have hC_sub_corner := pre.C_par_sub_corner
  have hC_ball2_sub4 := pre.C_par_ball2_sub_corner4
  have hU_own_body : ∀ (k : S.κ) (b : Bool),
      Disjoint
        ((if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ''
          {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2})
        (fb.B.S3.pkg.lift k).model.toThickened.thickening := fun k b => by
    cases b
    · exact swarmP1AExtra_tubed_inner_disj_ownBody QNF T hF_disj_body k false
    · exact swarmP1AExtra_tubed_inner_disj_ownBody QNF T hF_disj_body k true
  refine ⟨hU_own_body, ⟨?_⟩⟩
  exact {
    M_par_avoid_foreign_ribBox := fun k l hkl => by
      rw [Set.disjoint_left]; rintro y (hA | hB) ⟨z, hz, rfl⟩
      · have h4 : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
          hC_ball2_sub4 l ⟨z, swarmW09C_symRibUnivBox_subset_closedBall2 hz, rfl⟩
        rcases T.rng_sub (k, 2) hA with (hraw | himg) | hg
        · obtain ⟨p, hp⟩ := hraw
          have hmem_k : (C_par l).scaledEmbed z ∈ (pkg.CC.chart k).chart.imgBall := by
            change (pre.C_par l).scaledEmbed z ∈ _
            rw [← hp]
            exact hC_sub_corner k ((C_par k).scaledEmbed_subset_imgBall (hR_par k).le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
                (swarmW09C_symFlatMerA_mem_ball2 p)), rfl⟩)
          have hmem_l : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.imgBall :=
            (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le h4
          exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl) hmem_k hmem_l
        · exact Set.disjoint_left.mp (T.imgBall_symRib_clear (k, 2) l) himg ⟨z, hz, rfl⟩
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) l) hg h4
      · have h4 : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
          hC_ball2_sub4 l ⟨z, swarmW09C_symRibUnivBox_subset_closedBall2 hz, rfl⟩
        rcases T.rng_sub (k, 3) hB with (hraw | himg) | hg
        · obtain ⟨p, hp⟩ := hraw
          have hmem_k : (C_par l).scaledEmbed z ∈ (pkg.CC.chart k).chart.imgBall := by
            change (pre.C_par l).scaledEmbed z ∈ _
            rw [← hp]
            exact hC_sub_corner k ((C_par k).scaledEmbed_subset_imgBall (hR_par k).le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
                (swarmW09C_symFlatMerB_mem_ball2 p)), rfl⟩)
          have hmem_l : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.imgBall :=
            (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le h4
          exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl) hmem_k hmem_l
        · exact Set.disjoint_left.mp (T.imgBall_symRib_clear (k, 3) l) himg ⟨z, hz, rfl⟩
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) l) hg h4
    M_int_avoid_neck0 := fun k side u hu hmem => by
      obtain ⟨z, ⟨q, ⟨hB, hA⟩, rfl⟩, hzEq⟩ := hmem
      have hz_univ : symCore 0 q.1 ∈ swarmW09CSymCoreUnivBox := swarmW09C_symCore0_mem_symCoreUnivBox hB hA
      have hz_cl2 : symCore 0 q.1 ∈ Metric.closedBall (0 : Euc4) 2 :=
        Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz_univ)
      have hz_cl4 : (C_par k).scaledEmbed (symCore 0 q.1) ∈
          (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
        hC_ball2_sub4 k ⟨_, hz_cl2, rfl⟩
      have hraw_contra : ∀ (s : Bool) (p : StandardHandle), ‖(p.1 : Euc 2)‖ ≤ 1 / 2 →
          (if s then (C_par k).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p)
           else (C_par k).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p)) ≠
          (C_par k).scaledEmbed (symCore 0 q.1) := by
        intro s p hp hEq
        have hz_eq : (if s then symFlatMeridianB swarmW09CSymEtaM p
            else symFlatMeridianA swarmW09CSymEtaM p) = symCore 0 q.1 := by
          apply (C_par k).scaledEmbed_injOn (hR_par k).le
          · cases s
            · exact h24 (swarmW09C_symFlatMerA_mem_ball2 p)
            · exact h24 (swarmW09C_symFlatMerB_mem_ball2 p)
          · exact Metric.closedBall_subset_closedBall (by norm_num) hz_cl2
          · cases s <;> exact hEq
        cases s
        · exact swarmP1AExtra_symCore0_disj_symFlatMerA_half hA p hp hz_eq.symm
        · exact swarmP1AExtra_symCore0_disj_symFlatMerB_half hB p hp hz_eq.symm
      let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp0_eq : (if side then (T.M_tubed (k, 3)).framing else (T.M_tubed (k, 2)).framing) p0 =
          (C_par k).scaledEmbed (symCore 0 q.1) := by cases side <;> exact hzEq.symm
      by_cases h316 : (3 / 16 : ℝ) ≤ ‖(u : Euc 2)‖
      · cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp0_eq
          rw [T.outer_eq_316 (k, 2) p0 h316] at hp0_eq
          exact hraw_contra false p0 hu hp0_eq
        · simp only [↓reduceIte] at hp0_eq
          rw [T.outer_eq_316 (k, 3) p0 h316] at hp0_eq
          exact hraw_contra true p0 hu hp0_eq
      · have hlt : ‖(p0.1 : Euc 2)‖ < 3 / 16 := lt_of_not_ge h316
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp0_eq
          rcases T.in_added (k, 2) p0 hlt with (⟨p', hp', hqEq⟩ | himg) | hg
          · exact hraw_contra false p' (le_trans hp' (by norm_num)) (hqEq.trans hp0_eq)
          · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 2) k) (hp0_eq ▸ himg) ⟨_, hz_univ, rfl⟩
          · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) k) (hp0_eq ▸ hg) hz_cl4
        · simp only [↓reduceIte] at hp0_eq
          rcases T.in_added (k, 3) p0 hlt with (⟨p', hp', hqEq⟩ | himg) | hg
          · exact hraw_contra true p' (le_trans hp' (by norm_num)) (hqEq.trans hp0_eq)
          · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 3) k) (hp0_eq ▸ himg) ⟨_, hz_univ, rfl⟩
          · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) k) (hp0_eq ▸ hg) hz_cl4
    W_avoid_neck0 := fun k l x q hB hA hEq => by
      have hz_univ : symCore 0 q.1 ∈ swarmW09CSymCoreUnivBox := swarmW09C_symCore0_mem_symCoreUnivBox hB hA
      have hz4 : swarmW09CSymScale35 • symCore 0 q.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz_univ))
      change (S.whitney l).core x = (C_par k).scaledEmbed (symCore 0 q.1) at hEq
      rw [swarmW09CSymChart35_scaledEmbed_eq] at hEq
      by_cases hkl : k = l
      · subst hkl
        have hQ := QNF.hQNF_own_sub k x _ hz4 hEq
        have hQ0 : symCore 0 q.1 ∈ DiffTop.ModelWhitneyQuarter := by
          rcases hQ with ⟨h0, h1, h2, h3⟩
          simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at h0 h1 h2 h3
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hqp : q = symHitPole := (swarmW09C_symCore0_mem_whitneyQuarter_iff q).mp hQ0
        subst hqp
        rw [symCore_at_hitPole, ← swarmW09CSymChart35_scaledEmbed_eq] at hEq
        exact ⟨rfl, by
          by_contra hn
          exact pre.x_sym_not_dp k k x (fun e => hn (Prod.mk.inj e).2) (hEq.trans (pre.x_sym_hit k).symm), rfl⟩
      · exact False.elim (Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl) ⟨_, hz4, rfl⟩ ⟨x, hEq⟩)
    M_par_avoid_bodyModelDisc := fun k l => by
      rw [Set.disjoint_left]; rintro y hyM ⟨z, hz, rfl⟩
      obtain ⟨hzQ, hz4, hz0_lo, hz0_hi, hz2_lo, hz2_hi⟩ := swarmP1AExtra_bodyDisc_props hz
      have hnot_th : close2CornerEmbedUnit true ((B.setup.itemC (B.eκ l)).ε_c • z) ∉
          Metric.thickening (B.setup.itemR (B.eκ l)).r_e parabLensBdry4D :=
        swarmV5Seal_quarter_disc_not_thick (B.setup.itemC (B.eκ l)).hε_c_pos
          (B.setup.itemC (B.eκ l)).hε_c_le
          ((swarmW09C_itemR_re_lt_div30 B.setup (B.eκ l)).trans (by linarith [(B.setup.itemC (B.eκ l)).hε_c_pos]))
          hzQ hz0_lo hz0_hi hz2_lo hz2_hi
      obtain ⟨xw, _, _, hxw_eq, _⟩ := QNF.hQNF_own_surj l z ⟨hzQ, hz4⟩ hnot_th
      have hyW : (pkg.CC.chart l).chart.scaledEmbed z ∈ Set.range (S.whitney l).framing :=
        (S.whitney l).range_core_subset ⟨xw, hxw_eq⟩
      have hraw_disj : ∀ (s : Bool) (p : StandardHandle),
          (C_par k).scaledEmbed (if s then symFlatMeridianB swarmW09CSymEtaM p
            else symFlatMeridianA swarmW09CSymEtaM p) ≠ (pkg.CC.chart l).chart.scaledEmbed z := by
        intro s p hEq
        by_cases hkl : k = l
        · subst hkl
          rw [swarmW09CSymChart35_scaledEmbed_eq] at hEq
          have hz_eq := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
            (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (by
              cases s
              · exact swarmW09C_symFlatMerA_mem_ball2 p
              · exact swarmW09C_symFlatMerB_mem_ball2 p))) hz4 hEq
          cases s
          · have h0 := congrArg (fun v : Euc4 => v 0) hz_eq
            have hp0 : |(p.1 : Euc 2) 0| ≤ 1 :=
              (show |(p.1 : Euc 2) 0| ≤ ‖(p.1 : Euc 2)‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.1 : Euc 2) 0).trans
                (norm_le_one_of_closedD2 p.1)
            have hA0 : symFlatMeridianA swarmW09CSymEtaM p 0 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
              rw [← swarmW09C_symFlatMerAExt_handle]; rfl
            simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35, hA0] at h0
            linarith [(abs_le.mp hp0).2]
          · have h0 := congrArg (fun v : Euc4 => v 0) hz_eq
            have hv0 : |(p.2 : Euc 2) 0| ≤ 1 :=
              (show |(p.2 : Euc 2) 0| ≤ ‖(p.2 : Euc 2)‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.2 : Euc 2) 0).trans
                (norm_le_one_of_closedD2 p.2)
            have hB0 : symFlatMeridianB swarmW09CSymEtaM p 0 = -1 + swarmW09CSymEtaM * (p.2 : Euc 2) 0 := by
              rw [← swarmW09C_symFlatMerBExt_handle]; rfl
            simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h0
            rw [hB0] at h0
            simp only [swarmW09CSymScale35, swarmW09CSymEtaM] at h0
            linarith [(abs_le.mp hv0).2]
        · have hk_img : (pkg.CC.chart l).chart.scaledEmbed z ∈ (pkg.CC.chart k).chart.imgBall := by
            rw [← hEq]
            exact hC_sub_corner k ((C_par k).scaledEmbed_subset_imgBall (hR_par k).le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (by
                cases s
                · exact swarmW09C_symFlatMerA_mem_ball2 p
                · exact swarmW09C_symFlatMerB_mem_ball2 p)), rfl⟩)
          have hl_img : (pkg.CC.chart l).chart.scaledEmbed z ∈ (pkg.CC.chart l).chart.imgBall :=
            (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le ⟨z, hz4, rfl⟩
          exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl) hk_img hl_img
      rcases hyM with hA | hB
      · rcases T.rng_sub (k, 2) hA with (⟨p, hp⟩ | himg) | hg
        · exact hraw_disj false p hp
        · exact Set.disjoint_left.mp (T.imgBall_whitney_clear (k, 2)) himg (mem_iUnion.mpr ⟨l, hyW⟩)
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) l) hg ⟨z, hz4, rfl⟩
      · rcases T.rng_sub (k, 3) hB with (⟨p, hp⟩ | himg) | hg
        · exact hraw_disj true p hp
        · exact Set.disjoint_left.mp (T.imgBall_whitney_clear (k, 3)) himg (mem_iUnion.mpr ⟨l, hyW⟩)
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) l) hg ⟨z, hz4, rfl⟩
  }

#print axioms cdxAstra25_tubingExtra

private def precursorTag (s f : Bool) : Fin 4 := if f then (if s then 3 else 2) else (if s then 1 else 0)

private lemma precursorTag_inj {s f t g : Bool} (h : precursorTag s f = precursorTag t g) :
    s = t ∧ f = g := by
  revert h
  cases s <;> cases f <;> cases t <;> cases g <;> decide

/-- On the legal Euclidean two-disc input, the four M1 precursor cores are
collectively embedded and have the own-body and contraction clearances. -/
theorem cdxAstra25_euclidean_clean_M1 (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η)))
      (fb : SwarmV5FinalBase η P A) (pre : SwarmV5FinalM1Pre fb),
      A.F = witnessDisc ∧ (∀ i, (A.G i).core = (a4WitnessDual i).core) ∧
      Nonempty fb.B.S3.S.κ ∧ Subsingleton fb.B.S3.S.κ ∧
      (∀ (k : fb.B.S3.S.κ) (b : Bool), Disjoint
        ((if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ''
          {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2})
        (fb.B.S3.pkg.lift k).model.toThickened.thickening) ∧
      Nonempty (SwarmW09CFinalM1Extra fb pre) ∧
      ∀ i j (x y : ClosedD2),
        cdxAstra25_precursorFrame pre i (x,⟨0, mem_closedBall_self zero_le_one⟩) =
          cdxAstra25_precursorFrame pre j (y,⟨0, mem_closedBall_self zero_le_one⟩) → i = j ∧ x = y := by
  intro P
  obtain ⟨A,Q,T,ne,hF,hG,own,inj⟩ := cdxAstra25_euclidean_first_piping_joint_injective η
  let fb := cdxAstra25_tubingBase Q T
  let pre := cdxAstra25_tubingPre Q T
  obtain ⟨hown,hex⟩ := cdxAstra25_tubingExtra Q T own
  refine ⟨A,fb,pre,hF,hG,ne,(cdxAstra25_first_piping_one_label Q.Q hF).2.1,hown,hex,?_⟩
  have frame (k : Q.Q.B.S3.S.κ) (s f : Bool) (x : ClosedD2) :
      cdxAstra25_precursorFrame pre ((k,s),f) (x,⟨0,mem_closedBall_self zero_le_one⟩) =
      (T.M_tubed (k,precursorTag s f)).core x := by cases s <;> cases f <;> rfl
  rintro ⟨⟨k,s⟩,f⟩ ⟨⟨l,t⟩,g⟩ x y he
  have hit := (frame k s f x).symm.trans (he.trans (frame l t g y))
  have e : ((k,precursorTag s f),x) = ((l,precursorTag t g),y) := inj hit
  obtain ⟨ekl,exy⟩ := Prod.mk.inj e
  obtain ⟨hkl,ht⟩ := Prod.mk.inj ekl
  obtain ⟨hs,hf⟩ := precursorTag_inj ht
  exact ⟨Prod.ext (Prod.ext hkl hs) hf,exy⟩

/-- A concrete nonempty family of embedded symmetric contraction spheres,
disjoint from both unshifted first-piping meridians. -/
theorem cdxAstra25_euclidean_clean_symmetric_contraction (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η)))
      (fb : SwarmV5FinalBase η P A) (pre : SwarmV5FinalM1Pre fb) (ε : fb.B.S3.S.κ → ℝ)
      (S : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε),
      A.F = witnessDisc ∧ Nonempty fb.B.S3.S.κ ∧ (∀ k, 0 < ε k ∧ ε k ≤ 1/64) ∧
      (∀ k l b q x, (S.sph k).sphere.core q ≠ (swarmW13_part2C_Udisc fb l b).core x) ∧
      ∀ k l q p, (S.sph k).sphere.core q = (S.sph l).sphere.core p → (k,q) = (l,p) := by
  intro P
  obtain ⟨A,fb,pre,hF,_,ne,sub,_,_,h⟩ := cdxAstra25_euclidean_clean_M1 η
  let _ : Subsingleton fb.B.S3.S.κ := sub
  obtain ⟨ε,hε,hs⟩ := cdxAstra25_clean_contraction_width pre h
  obtain ⟨S⟩ := pre.build_sym ε (fun k => (hε k).1) (fun k => (hε k).2.1)
  exact ⟨A,fb,pre,ε,S,hF,ne,fun k => ⟨(hε k).1,(hε k).2.1⟩,
    hs ε (fun k => (hε k).1) (fun _ => le_rfl) S⟩

#print axioms cdxAstra25_euclidean_clean_M1
#print axioms cdxAstra25_euclidean_clean_symmetric_contraction
end Poincare4DModern.Core
