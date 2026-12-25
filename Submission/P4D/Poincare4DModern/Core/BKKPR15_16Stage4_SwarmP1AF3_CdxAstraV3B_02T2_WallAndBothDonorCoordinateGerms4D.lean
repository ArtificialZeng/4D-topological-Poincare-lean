import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_13_ActualWallCenterAndTwoFlanks4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous local coordinates in one selected sheet at the signed wall
and the two assigned puncture poles. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private assigned_offset_angle from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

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

/-- The three specified local coordinate germs coexist with the source
support, retained fibers, and body radius of the single transferred family. -/
theorem cdxAstraV3B_wall_and_both_donor_coordinate_germs_of_width
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ e : S2BPuncIdx Sel → ℝ) (he0 : ∀ p, e p ≠ 0) (he : ∀ p, |e p| ≤ 1/4)
    (cut : S2BPuncIdx Sel → ℝ) (hcut : ∀ p, 0 < cut p) :
    let target0 (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8*D.num.offset p)))
      (θ₀ p) (e p) (WithLp.toLp 2 ![1,0,0,0])
    ∃ (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2),
      (∀ p, 0 < s p ∧ s p < cut p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 = target0 p) ∧
      (∀ p, target0 p ∈ v6StepDKbB Qv) ∧
      (∀ p, ∀ k, target0 p ∉ (S1.T k).stage.toThickened.thickening) ∧
      Injective (fun p : S2BPuncIdx Sel => (C p.1).disc.core p.2.1) ∧
      (∀ p b, (C p.1).disc.core (w p (some b)) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ x (q : StandardHandle),
        (∀ (u : Sel.P x) b, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ b).1‖) →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ≠
        (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∧
      ∀ (p : S2BPuncIdx Sel) (t : Option Bool),
        let q : StandardHandle := (w p t,⟨0,mem_closedBall_self zero_le_one⟩)
        ∃ (d : ℝ) (A : Euc4 → Euc4), 0 < d ∧ A 0 = 0 ∧
          ContDiffOn ℝ ∞ A (ball 0 d) ∧ Bijective (fderiv ℝ A 0) ∧
          ∀ z ∈ ball 0 d, (C p.1).disc.extMap (handleToEuc4 q + A z) =
            match t with
            | none => swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
                (Real.arcsin (-(8*D.num.offset p))) (θ₀ p) (e p) ((WithLp.toLp 2 ![1,0,0,0]) + z)
            | some b => ((R b).torus p).torusMap (torusChordMap z) := by
  intro target0
  obtain ⟨C,s,w,hs,hw,hMove,hMb,hMs,hIn,hFlank,hOut,hKeep,hCol,hSmall,hLF,hNe⟩ :=
    cdxSolV3B_actual_wallCenter_and_twoFlank_transfers hCorner D R θ₀ e cut hcut
  refine ⟨C,s,w,hs,hw,hMove,hMb,hMs,hIn,hFlank,hOut,hKeep,hCol,hSmall,hLF,hNe,?_⟩
  intro p t
  cases t with
  | none =>
    intro q
    let z₀ : Euc4 := WithLp.toLp 2 ![1,0,0,0]
    have hz : z₀ ∈ sub24Seal06WallBox := by norm_num [z₀,sub24Seal06WallBox]
    obtain ⟨hcd,hbij,_,_,_⟩ := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner
      (cdxAstra25_partnerBase Sel p) (θ₀ := θ₀ p) (assigned_offset_angle (D.num.offset_bd p)).1
      (he0 p) (he p)
    apply cdxAstraV3B_cap_centered_regular_germ (C p.1) q sub24Seal06WallBox_isOpen hz hcd (hbij _ hz)
    rw [(C p.1).disc.extMap_eq q]
    change (C p.1).disc.core (w p none) = target0 p
    rw [(hw p).1]
    exact hMove p
  | some b =>
    intro q
    let T := (R b).torus p
    open SwarmV5 in
    have reg : ∃ U : Set Euc4, IsOpen U ∧ (0:Euc4) ∈ U ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (T.torusMap ∘ torusChordMap) U ∧
        Bijective (fderiv ℝ (chartAt Euc4 (T.torusMap (torusChordMap 0)) ∘ (T.torusMap ∘ torusChordMap)) 0) := by
      let U_tc : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 2} ∩
        torusChordMap ⁻¹' T.torusOpenDom
      have h0_pair : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
      have htc0_eq : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
        unfold torusChordMap; rw [h0_pair]
        simp [chordS1, torusBaseE0]
      have h0_Utc : (0 : Euc4) ∈ U_tc := by
        refine ⟨by change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2; rw [h0_pair, norm_zero]; norm_num, ?_⟩
        change torusChordMap 0 ∈ T.torusOpenDom
        apply (congrArg (fun y : Euc4 => y ∈ T.torusOpenDom) htc0_eq).mpr
        exact T.htor_dom_full ⟨torusBaseE0, torusBaseE0, 0,
          norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
      have hUtc_open : IsOpen U_tc :=
        contDiffOn_torusChordMap.continuousOn.isOpen_inter_preimage
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const) T.htor_open
      have hTe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T.torusMap ∘ torusChordMap) U_tc :=
        T.htor_cd.comp (contDiffOn_torusChordMap.mono Set.inter_subset_left).contMDiffOn
          (fun _ hw => hw.2)
      have hTe_bij : Function.Bijective
          (fderiv ℝ (chartAt Euc4 (T.torusMap (torusChordMap 0)) ∘
            (T.torusMap ∘ torusChordMap)) 0) := by
        let y0 := torusChordMap 0
        have hTcd0 : ContDiffAt ℝ ∞ (chartAt Euc4 (T.torusMap y0) ∘ T.torusMap) y0 :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := T.torusMap y0)).contMDiffAt
                ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp y0
              (T.htor_cd.contMDiffAt (T.htor_open.mem_nhds h0_Utc.2)))
        have htc_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 :=
          contDiffOn_torusChordMap.contDiffAt
            ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds h0_Utc.1)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T.torusMap y0) ∘
          T.torusMap) ∘ torusChordMap) 0)
        rw [fderiv_comp (0 : Euc4) (hTcd0.differentiableAt (by simp)) (htc_cd0.differentiableAt (by simp))]
        exact (T.htor_bij y0 h0_Utc.2).comp
          (swarmNeckGlue_torusChordMap_bijective_fderiv (w := 0) (by rw [h0_pair, norm_zero]; norm_num)
            (by rw [h0_pair, norm_zero]; norm_num))
      exact ⟨U_tc,hUtc_open,h0_Utc,hTe_cd,hTe_bij⟩
    obtain ⟨U,hU,h0,hcd,hbij⟩ := reg
    simpa only [zero_add,Function.comp_apply] using
      cdxAstraV3B_cap_centered_regular_germ (C p.1) q hU h0 hcd hbij
        (((C p.1).disc.extMap_eq q).trans (hFlank p b))

/-- The three specified local coordinate germs coexist with the source
support, retained fibers, and body radius of the single transferred family. -/
theorem cdxAstraV3B_wall_and_both_donor_coordinate_germs
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ : S2BPuncIdx Sel → ℝ)
    (cut : S2BPuncIdx Sel → ℝ) (hcut : ∀ p, 0 < cut p) :
    let target0 (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8*D.num.offset p)))
      (θ₀ p) (1/8) (WithLp.toLp 2 ![1,0,0,0])
    ∃ (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2),
      (∀ p, 0 < s p ∧ s p < cut p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 = target0 p) ∧
      (∀ p, target0 p ∈ v6StepDKbB Qv) ∧
      (∀ p, ∀ k, target0 p ∉ (S1.T k).stage.toThickened.thickening) ∧
      Injective (fun p : S2BPuncIdx Sel => (C p.1).disc.core p.2.1) ∧
      (∀ p b, (C p.1).disc.core (w p (some b)) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ x (q : StandardHandle),
        (∀ (u : Sel.P x) b, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ b).1‖) →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ≠
        (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∧
      ∀ (p : S2BPuncIdx Sel) (t : Option Bool),
        let q : StandardHandle := (w p t,⟨0,mem_closedBall_self zero_le_one⟩)
        ∃ (d : ℝ) (A : Euc4 → Euc4), 0 < d ∧ A 0 = 0 ∧
          ContDiffOn ℝ ∞ A (ball 0 d) ∧ Bijective (fderiv ℝ A 0) ∧
          ∀ z ∈ ball 0 d, (C p.1).disc.extMap (handleToEuc4 q + A z) =
            match t with
            | none => swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
                (Real.arcsin (-(8*D.num.offset p))) (θ₀ p) (1/8) ((WithLp.toLp 2 ![1,0,0,0]) + z)
            | some b => ((R b).torus p).torusMap (torusChordMap z) :=
  cdxAstraV3B_wall_and_both_donor_coordinate_germs_of_width hCorner D R θ₀
    (fun _ => 1/8) (fun _ => by norm_num) (fun _ => by norm_num) cut hcut

#print axioms cdxAstraV3B_wall_and_both_donor_coordinate_germs_of_width
#print axioms cdxAstraV3B_wall_and_both_donor_coordinate_germs
end Poincare4DModern.Core
