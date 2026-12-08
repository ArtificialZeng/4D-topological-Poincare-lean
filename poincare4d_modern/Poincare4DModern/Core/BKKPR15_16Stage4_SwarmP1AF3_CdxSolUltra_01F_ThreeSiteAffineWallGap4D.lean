import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_13_ActualWallCenterAndTwoFlanks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02E_FlankTransferOriginalHitAudit4D

/-! A precise gap audit for three separated source-site transfers:
the actual selected center is moved to the full wall, and the two
flanks to donor poles, but an intermediate parameter remains fixed
outside all three source supports. An affine signed-wall strip whose
flank coordinate is at most two would force that intermediate point
onto the wall. This excludes the naive affine-strip upgrade of the
three-point method, not a source replacement with a continuous
transition corridor. -/
set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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


/-- The intermediate point at one third of the positive flank
displacement lies outside every three-site source support, including
all three sites belonging to a different selected crossing. -/
theorem cdxSolUltra_threeSite_middle_fixed
    (cut s : S2BPuncIdx Sel → ℝ)
    (hs : ∀ p, 0 < s p ∧ s p < cut p)
    (hsep : ∀ x (u v : Sel.P x), u ≠ v →
        2 * cut ⟨x,u⟩ < ‖u.1.1 - v.1.1‖)
    (dir : Euc2) (hdir : ‖dir‖ = 1)
    (w : S2BPuncIdx Sel → Option Bool → ClosedD2)
    (hw : ∀ p, w p none = p.2.1 ∧
      (w p (some true)).1 = p.2.1.1 + s p • dir ∧
      (w p (some false)).1 = p.2.1.1 - s p • dir)
    (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
    (hFix : ∀ x (q : StandardHandle),
      (∀ (u : Sel.P x) b, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ b).1‖) →
      (C x).disc.framing q = (G.C x).disc.framing q) :
    ∀ p : S2BPuncIdx Sel, ∃ u : ClosedD2,
      u.1 = p.2.1.1 + (s p / 3) • dir ∧ u.1 ∈ OpenD2 ∧
      ∀ n : ClosedD2, (C p.1).disc.framing (u,n) = (G.C p.1).disc.framing (u,n) := by
  intro p
  let a := p.2.1.1 + (s p / 3) • dir
  have hp : ‖p.2.1.1‖ < 1 := (Sel.P_lt_rcol p.1 _ p.2.2).trans (G.hr_col p.1).2
  have hw1 : ‖(w p (some true)).1‖ ≤ 1 := mem_closedBall_zero_iff.mp (w p (some true)).2
  have haeq : a = (2/3 : ℝ) • p.2.1.1 + (1/3 : ℝ) • (w p (some true)).1 := by
    rw [(hw p).2.1]
    dsimp [a]
    module
  have ha : ‖a‖ < 1 := by
    rw [haeq]
    calc
      _ ≤ ‖(2/3 : ℝ) • p.2.1.1‖ + ‖(1/3 : ℝ) • (w p (some true)).1‖ := norm_add_le _ _
      _ = (2/3 : ℝ) * ‖p.2.1.1‖ + (1/3 : ℝ) * ‖(w p (some true)).1‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2/3 : ℝ)),
          Real.norm_of_nonneg (by norm_num : 0 ≤ (1/3 : ℝ))]
      _ < 1 := by linarith
  let u : ClosedD2 := ⟨a,mem_closedBall_zero_iff.mpr ha.le⟩
  refine ⟨u,rfl,mem_ball_zero_iff.mpr ha,?_⟩
  intro n
  apply hFix
  intro v b
  let q : S2BPuncIdx Sel := ⟨p.1,v⟩
  have hn (t : ℝ) : ‖t • dir‖ = |t| := by rw [norm_smul,Real.norm_eq_abs,hdir,mul_one]
  have haDist : ‖a - p.2.1.1‖ = s p / 3 := by
    rw [show a - p.2.1.1 = (s p/3) • dir by dsimp [a]; abel,hn,abs_of_pos (by linarith [(hs p).1])]
  have hsite : ‖(w q b).1 - v.1.1‖ ≤ s q := by
    cases b with
    | none =>
      rw [(hw q).1]
      change ‖v.1.1 - v.1.1‖ ≤ s q
      rw [sub_self,norm_zero]
      exact (hs q).1.le
    | some b =>
      cases b
      · rw [(hw q).2.2]
        change ‖v.1.1 - s q • dir - v.1.1‖ ≤ s q
        rw [show v.1.1 - s q • dir - v.1.1 = -(s q • dir) by abel,norm_neg,hn,abs_of_pos (hs q).1]
      · rw [(hw q).2.1]
        change ‖v.1.1 + s q • dir - v.1.1‖ ≤ s q
        rw [add_sub_cancel_left,hn,abs_of_pos (hs q).1]
  change s q / 4 ≤ ‖a - (w q b).1‖
  by_cases he : v = p.2
  · have hqp : q = p := by cases p; dsimp [q] at *; congr 1
    rw [hqp]
    cases b with
    | none =>
      rw [(hw p).1,haDist]; linarith [(hs p).1]
    | some b =>
      cases b
      · rw [(hw p).2.2]
        rw [show a - (p.2.1.1 - s p • dir) = (s p / 3 + s p) • dir by dsimp [a]; module,
          hn,abs_of_pos (by linarith [(hs p).1])]
        linarith [(hs p).1]
      · rw [(hw p).2.1]
        rw [show a - (p.2.1.1 + s p • dir) = (s p / 3 - s p) • dir by dsimp [a]; module,
          hn,abs_of_neg (by linarith [(hs p).1])]
        linarith [(hs p).1]
  · have hdist1 := hsep p.1 v p.2 he
    have hdist2 := hsep p.1 p.2 v (Ne.symm he)
    rw [norm_sub_rev] at hdist2
    have htri1 := norm_sub_le_norm_sub_add_norm_sub v.1.1 (w q b).1 a
    rw [norm_sub_rev v.1.1 (w q b).1, norm_sub_rev (w q b).1 a] at htri1
    have htri2 := norm_sub_le_norm_sub_add_norm_sub v.1.1 a p.2.1.1
    rw [haDist] at htri2
    change 2 * cut q < ‖v.1.1 - p.2.1.1‖ at hdist1
    change 2 * cut p < ‖v.1.1 - p.2.1.1‖ at hdist2
    linarith [(hs p).1,(hs p).2,(hs q).1,(hs q).2]

/-- Apply the literal real-wall membership theorem to the intermediate
point. Any proposed chart with r_u=1 and |w|≤2/3, with the usual
offset angle |sin θ|≤1/2, contradicts unchanged original clearance. -/
theorem cdxSolUltra_middle_not_affineWall
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
    (p : S2BPuncIdx Sel) (u : ClosedD2) (hu : u.1 ∈ OpenD2)
    (hKeep : (C p.1).disc.core u = (G.C p.1).disc.core u)
    (l : Qv.Q.S.κ) {θ θ₀ e t : ℝ} (hθ : |θ| ≤ 3/4)
    (hsin : |Real.sin θ| ≤ 1/2) (he : |e| ≤ 1/4) (ht : |t| ≤ 2) :
    (C p.1).disc.core u ≠
      swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,t/3,0,0]) := by
  intro hEq
  have hWall := cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) p.1 u
    (mem_ball_zero_iff.mp hu)
  apply hWall
  rw [← hKeep,hEq]
  let n : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have ht2 : |t/3| ≤ 2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]; linarith
  apply (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner l hθ he
    (r_u := 1) (w := t/3) (by norm_num) (by norm_num) ht2 n).mpr
  refine ⟨rfl,?_⟩
  have htsq : t^2 ≤ 4 := by nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have hssq : Real.sin θ ^ 2 ≤ (1/4 : ℝ) := by nlinarith [(abs_le.mp hsin).1,(abs_le.mp hsin).2]
  nlinarith


/-- On the very same actual family produced by the three-site transport,
the center hits the actual wall and the two flank parameters hit their
assigned poles, but a third-of-displacement source point cannot satisfy
the affine signed-wall formula with any admissible flank coordinate.
No new selection or independent choice of the moved cap is made. -/
theorem cdxSolUltra_actual_threeSite_transfer_has_affineWall_gap
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ e₀ : S2BPuncIdx Sel → ℝ)
    (limit : S2BPuncIdx Sel → ℝ) (hlimit : ∀ p, 0 < limit p) :
    let dir : Euc2 := WithLp.toLp 2 ![0,1]
    let target (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8*D.num.offset p)))
      (θ₀ p) (e₀ p) (WithLp.toLp 2 ![1,0,0,0])
    ∃ (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2),
      (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • dir ∧
        (w p (some false)).1 = p.2.1.1 - s p • dir) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 = target p) ∧
      (∀ p, target p ∈ v6StepDKbB Qv) ∧
      (∀ p, ∀ k, target p ∉ (S1.T k).stage.toThickened.thickening) ∧
      Injective (fun p : S2BPuncIdx Sel => (C p.1).disc.core p.2.1) ∧
      (∀ p b, (C p.1).disc.core (w p (some b)) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ≠
        (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∧
      ∀ p : S2BPuncIdx Sel, ∃ u : ClosedD2,
        u.1 = p.2.1.1 + (s p / 3) • dir ∧ u.1 ∈ OpenD2 ∧
        (∀ n : ClosedD2, (C p.1).disc.framing (u,n) = (G.C p.1).disc.framing (u,n)) ∧
        ∀ l : Qv.Q.S.κ, ∀ θ θ₁ e t : ℝ, |θ| ≤ 3/4 → |Real.sin θ| ≤ 1/2 →
          |e| ≤ 1/4 → |t| ≤ 2 →
          (C p.1).disc.core u ≠
            swCaseAAltRealWallChart Qv l θ θ₁ e (WithLp.toLp 2 ![1,t/3,0,0]) := by
  intro dir target
  obtain ⟨cut,hcut,hsep⟩ := cdxSolUltra_sourceFlank_separated_cutoffs limit hlimit
  obtain ⟨C,s,w,hs,hw,hMove,hWall,hStage,hInj,hFlank,hFix,hRet,hCollar,hSmall,hLF,hGone⟩ :=
    cdxSolV3B_actual_wallCenter_and_twoFlank_transfers hCorner D R θ₀ e₀ cut (fun p => (hcut p).1)
  have hdir : ‖dir‖ = 1 := by
    dsimp only [dir]
    have hsq : ‖(WithLp.toLp 2 ![0,1] : Euc2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0,1] : Euc2)]
  refine ⟨C,s,w,fun p => ⟨(hs p).1,(hs p).2.trans_le (hcut p).2⟩,hw,hMove,hWall,hStage,hInj,
    hFlank,hRet,hCollar,hSmall,hLF,hGone,?_⟩
  intro p
  obtain ⟨u,hu,huOpen,hKeep⟩ := cdxSolUltra_threeSite_middle_fixed cut s hs hsep dir hdir w hw C hFix p
  refine ⟨u,hu,huOpen,hKeep,?_⟩
  intro l θ θ₁ e t hθ hsin he ht
  exact cdxSolUltra_middle_not_affineWall hCorner C p u huOpen
    (hKeep ⟨0,mem_closedBall_self zero_le_one⟩) l hθ hsin he ht

#print axioms cdxSolUltra_threeSite_middle_fixed
#print axioms cdxSolUltra_middle_not_affineWall
#print axioms cdxSolUltra_actual_threeSite_transfer_has_affineWall_gap
end Poincare4DModern.Core
