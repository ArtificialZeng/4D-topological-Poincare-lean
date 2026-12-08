import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02U_TwoFlankSelectedPoleTransfers4D

/-!
Audit of the actual two-flank pole transfer. The displaced locations
move to their assigned donor poles, but that operation is supported in
two source balls around the displaced locations, not the selected
crossing itself. With separated source cutoffs the original selected
and retained frames are both exactly unchanged. Thus these transfers
alone cannot constitute a resolution of the original selected hits.
-/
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

/-- Choose one positive cutoff on each selected crossing, below every
requested cutoff, such that the closed support balls of radius twice
the cutoff contain no other selected center of the same branch. -/
theorem cdxSolUltra_sourceFlank_separated_cutoffs
    (limit : S2BPuncIdx Sel → ℝ) (hlimit : ∀ p, 0 < limit p) :
    ∃ cut : S2BPuncIdx Sel → ℝ,
      (∀ p, 0 < cut p ∧ cut p ≤ limit p) ∧
      ∀ x (u v : Sel.P x), u ≠ v →
        2 * cut ⟨x,u⟩ < ‖u.1.1 - v.1.1‖ := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have h (x : I) : ∃ c : Sel.P x → ℝ,
      (∀ u, 0 < c u ∧ c u ≤ limit ⟨x,u⟩) ∧
      ∀ u v : Sel.P x, u ≠ v → 2 * c u < ‖u.1.1-v.1.1‖ := by
    obtain ⟨n,e,a,ha,_,hdis,_⟩ :=
      swMultiGlue_actual_branch_crossing_balls Sel x (lam := 1) (R_lim := G.r_col x)
        zero_lt_one (by simp) (fun u => limit ⟨x,u⟩) (fun u => hlimit _)
    simp only [one_smul] at hdis
    let c (u : Sel.P x) := a (e.symm u)
    refine ⟨c,fun u => ⟨(ha _).1,by simpa only [Equiv.apply_symm_apply] using (ha (e.symm u)).2⟩,?_⟩
    intro u v huv
    have hsep := hdis (e.symm.injective.ne huv)
    simp only [Equiv.apply_symm_apply] at hsep
    by_contra hn
    have hm : v.1.1 ∈ closedBall u.1.1 (2*c u) :=
      mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm]; exact le_of_not_gt hn)
    exact disjoint_left.mp hsep hm
      (mem_closedBall_self (mul_nonneg (by norm_num) (ha (e.symm v)).1.le))
  choose c hc hsep using h
  exact ⟨fun p => c p.1 p.2,fun p => hc p.1 p.2,hsep⟩

/-- Under separated cutoffs, any modification restricted to the two
flank balls leaves the entire normal fiber of every original selected
crossing unchanged. Only the displacement identities and the precise
outside-ball framing identity are needed. -/
theorem cdxSolUltra_original_center_fixed_by_flank_support
    (cut s : S2BPuncIdx Sel → ℝ)
    (hs : ∀ p, 0 < s p ∧ s p < cut p)
    (hsep : ∀ x (u v : Sel.P x), u ≠ v →
        2 * cut ⟨x,u⟩ < ‖u.1.1 - v.1.1‖)
    (dir : S2BPuncIdx Sel → Euc2) (hdir : ∀ p, ‖dir p‖ = 1)
    (w : S2BPuncIdx Sel → Bool → ClosedD2)
    (hw : ∀ p, (w p true).1 = p.2.1.1 + s p • dir p ∧
                 (w p false).1 = p.2.1.1 - s p • dir p)
    (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
    (hFix : ∀ x (q : StandardHandle),
      (∀ (u : Sel.P x) b, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ b).1‖) →
      (C x).disc.framing q = (G.C x).disc.framing q) :
    ∀ (p : S2BPuncIdx Sel) (n : ClosedD2),
      (C p.1).disc.framing (p.2.1,n) = (G.C p.1).disc.framing (p.2.1,n) := by
  intro p n
  apply hFix
  intro u b
  let p' : S2BPuncIdx Sel := ⟨p.1,u⟩
  have hn : ‖(w p' b).1 - u.1.1‖ = s p' := by
    have hnorm : ‖s p' • dir p'‖ = s p' := by
      rw [norm_smul,Real.norm_of_nonneg (hs p').1.le,hdir,mul_one]
    cases b
    · rw [(hw p').2]
      change ‖u.1.1 - s p' • dir p' - u.1.1‖ = s p'
      rw [show u.1.1 - s p' • dir p' - u.1.1 = -(s p' • dir p') by abel,norm_neg,hnorm]
    · rw [(hw p').1]
      change ‖u.1.1 + s p' • dir p' - u.1.1‖ = s p'
      rw [add_sub_cancel_left,hnorm]
  change s p' / 4 ≤ ‖p.2.1.1 - (w p' b).1‖
  by_cases heq : u = p.2
  · rw [norm_sub_rev]
    have he : u.1.1 = p.2.1.1 := congrArg (fun t : Sel.P p.1 => t.1.1) heq
    rw [he] at hn
    rw [hn]
    linarith [(hs p').1]
  · have hdist := hsep p.1 u p.2 heq
    have htri := norm_sub_le_norm_sub_add_norm_sub u.1.1 (w p' b).1 p.2.1.1
    rw [norm_sub_rev u.1.1 (w p' b).1,hn, norm_sub_rev (w p' b).1 p.2.1.1] at htri
    linarith [(hs p').1,(hs p').2]

/-- Actual two-bank pole transfers exist on the given original selected
family, but on the same transported cap family ALL the original selected
double-point equalities still hold. The theorem also retains the full
selected and retained normal fibers, so an equality of the new displaced
centers with their donors must not be mistaken for crossing removal. -/
theorem cdxSolUltra_twoFlank_pole_transfers_preserve_original_hits
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (dir : S2BPuncIdx Sel → Euc2) (hdir : ∀ p, ‖dir p‖ = 1)
    (limit : S2BPuncIdx Sel → ℝ) (hlimit : ∀ p, 0 < limit p) :
    ∃ (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Bool → ClosedD2),
      (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p, (w p true).1 = p.2.1.1 + s p • dir p ∧ (w p false).1 = p.2.1.1 - s p • dir p) ∧
      (∀ p b, (C p.1).disc.core (w p b) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ (p : S2BPuncIdx Sel) (n : ClosedD2),
        (C p.1).disc.framing (p.2.1,n) = (G.C p.1).disc.framing (p.2.1,n)) ∧
      (∀ (p : S2BPuncIdx Sel) (n : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,n) = (G.C y.1).disc.framing (y.2,n)) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 =
        (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) := by
  obtain ⟨cut,hcut,hsep⟩ := cdxSolUltra_sourceFlank_separated_cutoffs limit hlimit
  obtain ⟨C,s,w,hs,hw,hMove,hFix,hRet,_,hDiam,hLF⟩ :=
    cdxAstraV3B_two_flank_selected_pole_transfers hFull R dir hdir cut (fun p => (hcut p).1)
  have hKeep := cdxSolUltra_original_center_fixed_by_flank_support cut s hs hsep dir hdir w hw C hFix
  refine ⟨C,s,w,fun p => ⟨(hs p).1,(hs p).2.trans_le (hcut p).2⟩,hw,hMove,hKeep,hRet,?_,hDiam,hLF⟩
  intro p
  let n : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have h₁ : (C p.1).disc.core p.2.1 = (G.C p.1).disc.core p.2.1 := hKeep p n
  have h₂ : (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 =
      (G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 := hRet p n
  exact h₁.trans ((Sel.partner_hit p.1 p.2).trans h₂.symm)

#print axioms cdxSolUltra_sourceFlank_separated_cutoffs
#print axioms cdxSolUltra_original_center_fixed_by_flank_support
#print axioms cdxSolUltra_twoFlank_pole_transfers_preserve_original_hits
end Poincare4DModern.Core
