import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A1_DisjointBallsAndBands4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_13_ActualWallCenterAndTwoFlanks4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Separate the three actual parameter sites of each source transfer,
including from every retained partner on the same branch. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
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

/-- One choice of cutoff gives room for all three sites at every subsequent
smaller displacement. The support radii can be chosen after that displacement. -/
theorem cdxAstraV3B_three_site_source_rooms (limit : S2BPuncIdx Sel → ℝ)
    (hlimit : ∀ p, 0 < limit p) :
    ∃ cut : S2BPuncIdx Sel → ℝ, (∀ p, 0 < cut p ∧ cut p ≤ limit p) ∧
    ∀ (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2),
      (∀ p, 0 < s p ∧ s p < cut p) →
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) →
      ∀ x, let c (i : Sel.P x × Option Bool) := (w ⟨x,i.1⟩ i.2).1
        ∃ a : Sel.P x × Option Bool → ℝ, (∀ i, 0 < a i) ∧
          (∀ i, ‖c i‖ + 6*a i < G.r_col x) ∧
          (Pairwise fun i j => 6*a i + 6*a j < dist (c i) (c j)) ∧
          ∀ i (p : S2BPuncIdx Sel), (Sel.partner p.1 p.2).1 = x →
            6*a i < dist (c i) (Sel.partner p.1 p.2).2.1 := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have rooms (x : I) : ∃ b : Sel.P x → ℝ,
      (∀ u, 0 < b u ∧ b u ≤ limit ⟨x,u⟩) ∧
      (∀ u, closedBall u.1.1 (2*b u) ⊆ ball (0:Euc2) (G.r_col x)) ∧
      (Pairwise fun u v : Sel.P x => Disjoint (closedBall u.1.1 (2*b u)) (closedBall v.1.1 (2*b v))) ∧
      ∀ u (p : S2BPuncIdx Sel), (Sel.partner p.1 p.2).1 = x →
        (Sel.partner p.1 p.2).2.1 ∉ closedBall u.1.1 (2*b u) := by
    obtain ⟨n,e,r,hr,hin,hdis,hret⟩ := swMultiGlue_actual_branch_crossing_balls Sel x
      (lam := 1) (R_lim := G.r_col x) zero_lt_one (by simp) (fun u => limit ⟨x,u⟩)
      (fun u => hlimit _)
    simp only [one_smul] at hin hdis hret
    refine ⟨fun u => r (e.symm u), fun u => ?_, fun u => ?_, fun u v huv => ?_, fun u p hp => ?_⟩
    · simpa using hr (e.symm u)
    · simpa using hin (e.symm u)
    · simpa using hdis (e.symm.injective.ne huv)
    · simpa using hret (e.symm u) p.1 p.2 hp
  choose b hb hroom hdis hret using rooms
  refine ⟨fun p => b p.1 p.2,fun p => hb p.1 p.2,?_⟩
  intro s w hs hw x c
  let J := Sel.P x × Option Bool
  let dir : Euc2 := WithLp.toLp 2 ![0,1]
  have hd : ‖dir‖ = 1 := by
    have h : ‖dir‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; norm_num [dir]
    nlinarith [norm_nonneg dir]
  have hnear (i : J) : dist (c i) i.1.1.1 ≤ s ⟨x,i.1⟩ := by
    rcases i with ⟨u,t⟩
    let p : S2BPuncIdx Sel := ⟨x,u⟩
    have hnorm : ‖s p • dir‖ = s p := by rw [norm_smul,Real.norm_of_nonneg (hs p).1.le,hd,mul_one]
    change dist (w p t).1 u.1.1 ≤ s p
    cases t with
    | none => rw [(hw p).1,dist_self]; exact (hs p).1.le
    | some t =>
      cases t
      · rw [(hw p).2.2,dist_eq_norm]
        change ‖u.1.1 - s p • dir - u.1.1‖ ≤ s p
        rw [show u.1.1 - s p • dir - u.1.1 = -(s p • dir) by abel,norm_neg,hnorm]
      · rw [(hw p).2.1,dist_eq_norm]
        change ‖u.1.1 + s p • dir - u.1.1‖ ≤ s p
        rw [add_sub_cancel_left,hnorm]
  have hin (i : J) : c i ∈ closedBall i.1.1.1 (2*b x i.1) :=
    mem_closedBall.mpr ((hnear i).trans (by linarith [(hs ⟨x,i.1⟩).2,(hb x i.1).1]))
  have hc_inj : Injective c := by
    rintro ⟨u,t⟩ ⟨v,t'⟩ he
    by_cases h : u = v
    · subst v
      congr 1
      let p : S2BPuncIdx Sel := ⟨x,u⟩
      have hp := (hs p).1
      have hz := congrArg (fun z : Euc2 => z 1) he
      change (w p t).1 1 = (w p t').1 1 at hz
      let coord : Option Bool → ℝ
        | none => p.2.1.1 1
        | some true => p.2.1.1 1 + s p
        | some false => p.2.1.1 1 - s p
      have val (k : Option Bool) : (w p k).1 1 = coord k := by
        rcases k with _ | (_ | _)
        · rw [(hw p).1]
        · rw [(hw p).2.2]
          simp [coord,PiLp.sub_apply,PiLp.smul_apply]
        · rw [(hw p).2.1]
          simp [coord,PiLp.add_apply,PiLp.smul_apply]
      have eqn := (val t).symm.trans (hz.trans (val t'))
      rcases t with _ | (_ | _) <;> rcases t' with _ | (_ | _) <;>
        first | rfl | (exfalso; dsimp [coord] at eqn; linarith only [hp,eqn])
    · exact (disjoint_left.mp (hdis x h) (hin ⟨u,t⟩) (he.symm ▸ hin ⟨v,t'⟩)).elim
  let e := (Fintype.equivFin J).symm
  obtain ⟨r,hr,hrCol,_,hrSep,_,_⟩ :=
    swMultiGlue_alloc_disjoint_support_balls (c ∘ e) (hc_inj.comp e.injective)
      (fun i => mem_ball_zero_iff.mp (hroom x (e i).1 (hin (e i))))
      (fun j : Fin 0 => j.elim0) (fun _ j => j.elim0)
      (fun i => s ⟨x,(e i).1⟩/4) (fun i => by have h := (hs ⟨x,(e i).1⟩).1; positivity)
  let a (i : J) := r (e.symm i)/3
  have ha (i : J) : 6*a i = 2*r (e.symm i) := by dsimp [a]; ring
  refine ⟨a,fun i => div_pos (hr _).1 (by norm_num),fun i => ?_,fun i j hij => ?_,fun i p hp => ?_⟩
  · rw [ha]
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hrCol (e.symm i)
  · change 6*a i + 6*a j < dist (c i) (c j)
    rw [ha i,ha j,dist_eq_norm]
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hrSep (e.symm.injective.ne hij)
  · have hdist := not_le.mp (mt mem_closedBall.mpr (hret x i.1 p hp))
    rw [dist_comm] at hdist
    have htri := dist_triangle i.1.1.1 (c i) (Sel.partner p.1 p.2).2.1
    rw [dist_comm i.1.1.1 (c i)] at htri
    have hcut := (hr (e.symm i)).2
    simp only [Equiv.apply_symm_apply] at hcut
    rw [ha]
    have hless : s ⟨x,i.1⟩ < b x i.1 := (hs ⟨x,i.1⟩).2
    linarith only [hnear i,hless,hcut,hdist,htri,(hs ⟨x,i.1⟩).1]

#print axioms cdxAstraV3B_three_site_source_rooms
end Poincare4DModern.Core
