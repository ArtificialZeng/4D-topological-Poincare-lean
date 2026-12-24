import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T2_WallAndBothDonorCoordinateGerms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y4_ThreeSiteSourceRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z1_FramedPatchDisks4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Full normal disks at the actual wall center and both assigned donor poles. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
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


private theorem wall_scaled_normal (l : Qv.Q.S.κ) (θ θ₀ k : ℝ)
    (σ : Bool) (u v : Euc2) :
    swCaseAAltRealWallChart Qv l θ θ₀ (1/8)
      ((WithLp.toLp 2 ![1,0,0,0] : Euc4) +
        cdxAstraV3B_coordinateFlip 0 σ (euc2ProdToEuc4 (u,k • v))) =
    swCaseAAltRealWallChart Qv l θ θ₀ (k/8)
      (WithLp.toLp 2 ![1 + (if σ then -(u 0) else u 0),u 1,v 0,v 1]) := by
  let z : Euc4 := (WithLp.toLp 2 ![1,0,0,0] : Euc4) +
    cdxAstraV3B_coordinateFlip 0 σ (euc2ProdToEuc4 (u,k • v))
  have hz0 : z 0 = 1 + (if σ then -(u 0) else u 0) := by cases σ <;> rfl
  have hz1 : z 1 = 0 + u 1 := by cases σ <;> rfl
  have hz2 : z 2 = 0 + k * v 0 := by cases σ <;> rfl
  have hz3 : z 3 = 0 + k * v 1 := by cases σ <;> rfl
  unfold swCaseAAltRealWallChart swCaseAAltRealWallModel
  apply congrArg _
  apply congrArg swarmMeridianBExt
  apply congrArg euc2ProdToEuc4
  change (z 0 • rotAngle2D (θ₀ + (1/8) * z 2) torusBaseE0,
    WithLp.toLp 2 ![z 1 * (Real.cos (θ + (1/8)*z 3) / Real.cos θ),Real.sin (θ + (1/8)*z 3)]) = _
  rw [hz0,hz1,hz2,hz3,zero_add,zero_add,zero_add,
    show (1/8:ℝ) * (k * v 0) = k/8 * v 0 by ring,
    show (1/8:ℝ) * (k * v 1) = k/8 * v 1 by ring]
  rfl

/-- One cap per original branch realizes the wall chart on a positive base
disk with its full closed normal disk. Both flanks on that same cap agree
on framed disks with their assigned donor chord charts. -/
theorem cdxAstraV3B_actual_wall_and_donor_framed_disks
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ limit : S2BPuncIdx Sel → ℝ) (hlim : ∀ p, 0 < limit p) :
    ∃ (B : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2)
      (σ : S2BPuncIdx Sel → Option Bool → Bool) (d k : S2BPuncIdx Sel → Option Bool → ℝ),
      (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ p t, 0 < d p t ∧ d p t ≤ s p / 8 ∧ 0 < k p t ∧ k p t ≤ 1) ∧
      (∀ x (q : StandardHandle), (∀ (u : Sel.P x) t, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ t).1‖) →
        (B x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (B y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (B x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (B x).disc.framing)) ∧
      LocallyFinite (fun x => range (B x).disc.framing) ∧
      (∀ (p : S2BPuncIdx Sel) (u : Euc2) (v : ClosedD2), ‖u‖ ≤ d p none →
        (B p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1 + u,v.1)) =
          swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
            (Real.arcsin (-(8*D.num.offset p))) (θ₀ p) (k p none / 8)
            (WithLp.toLp 2 ![1 + (if σ p none then -(u 0) else u 0),u 1,v.1 0,v.1 1])) ∧
      ∀ (p : S2BPuncIdx Sel) (b : Bool) (u : Euc2) (v : ClosedD2), ‖u‖ ≤ d p (some b) →
        (B p.1).disc.extMap (euc2ProdToEuc4 ((w p (some b)).1 + u,v.1)) =
          ((R b).torus p).torusMap (torusChordMap (cdxAstraV3B_coordinateFlip 0 (σ p (some b))
            (euc2ProdToEuc4 (u,k p (some b) • v.1)))) := by
  classical
  obtain ⟨cut,hcut,hRooms⟩ := cdxAstraV3B_three_site_source_rooms limit hlim
  obtain ⟨C,s,w,hs,hw,_,_,_,_,_,hOut,hRet,hCol,hSmall,hLF,_,hGerm⟩ :=
    cdxAstraV3B_wall_and_both_donor_coordinate_germs hCorner D R θ₀ cut (fun p => (hcut p).1)
  let J (x) := Sel.P x × Option Bool
  let c x (i : J x) := (w ⟨x,i.1⟩ i.2).1
  let F (p : S2BPuncIdx Sel) (t : Option Bool) (z : Euc4) : M := match t with
    | none => swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
        (Real.arcsin (-(8*D.num.offset p))) (θ₀ p) (1/8) ((WithLp.toLp 2 ![1,0,0,0]) + z)
    | some b => ((R b).torus p).torusMap (torusChordMap z)
  choose a ha hin hsep hret using hRooms s w hs hw
  let rad x (i : J x) := min (a x i) (s ⟨x,i.1⟩ / 4)
  have hr x (i : J x) : 0 < rad x i := lt_min (ha x i) (div_pos (hs _).1 (by norm_num))
  have hlo x (i : J x) : rad x i ≤ a x i := min_le_left _ _
  have bound x (i : J x) : ‖c x i‖ + rad x i < G.r_col x := by
    have hh := hin x i
    change ‖c x i‖ + 6 * a x i < _ at hh
    linarith [hlo x i,ha x i]
  have inside x (i : J x) : ball (c x i) (rad x i) ⊆ OpenD2 := by
    intro z hz
    have hdist := mem_ball.mp hz
    rw [dist_eq_norm] at hdist
    apply mem_ball_zero_iff.mpr
    linarith [norm_le_norm_sub_add z (c x i),bound x i,(G.hr_col x).2]
  have sepB x : Pairwise fun i j : J x => Disjoint (ball (c x i) (rad x i)) (ball (c x j) (rad x j)) := by
    intro i j hij
    apply ball_disjoint_ball
    have hh := hsep x hij
    change 6 * a x i + 6 * a x j < dist (c x i) (c x j) at hh
    linarith [hlo x i,hlo x j,ha x i,ha x j]
  choose B σ d k hd hSub hFix hPatch using fun x =>
    cdxAstraV3B_prescribe_framed_patch_disks (C x) (c x) (rad x) (hr x) (inside x) (sepB x)
      (fun i => F ⟨x,i.1⟩ i.2) (fun i => hGerm ⟨x,i.1⟩ i.2)
  refine ⟨B,s,w,fun p t => σ p.1 (p.2,t),fun p t => d p.1 (p.2,t),fun p t => k p.1 (p.2,t),
    fun p => ⟨(hs p).1,(hs p).2.trans_le (hcut p).2⟩,hw,?_,?_,?_,?_,
    fun x => (hSmall x).mono (hSub x),hLF.subset hSub,?_,?_⟩
  · intro p t
    obtain ⟨hd0,hd',hk,hk'⟩ := hd p.1 (p.2,t)
    have h := min_le_right (a p.1 (p.2,t)) (s p / 4)
    change d p.1 (p.2,t) ≤ min (a p.1 (p.2,t)) (s p / 4) / 2 at hd'
    exact ⟨hd0,by linarith,hk,hk'⟩
  · intro x q hq
    exact (hFix x q fun i => (min_le_right _ _).trans (hq i.1 i.2)).trans (hOut x q hq)
  · intro p v
    let y := Sel.partner p.1 p.2
    apply Eq.trans (hFix y.1 (y.2,v) ?_) (hRet p v)
    intro i
    have hh := hret y.1 i p rfl
    change 6 * a y.1 i < dist (c y.1 i) y.2.1 at hh
    rw [dist_comm,dist_eq_norm] at hh
    change rad y.1 i ≤ ‖y.2.1 - c y.1 i‖
    linarith [hlo y.1 i,ha y.1 i]
  · intro x q hq
    apply Eq.trans (hFix x q ?_) (hCol x q hq)
    intro i
    linarith [bound x i,norm_le_norm_sub_add q.1.1 (c x i)]
  · intro p u v hu
    have hp := hPatch p.1 (p.2,none) u v.1 hu (mem_closedBall_zero_iff.mp v.2)
    change (B p.1).disc.extMap (euc2ProdToEuc4 ((w p none).1 + u,v.1)) = _ at hp
    rw [(hw p).1] at hp
    exact hp.trans (wall_scaled_normal _ _ _ _ _ _ _)
  · intro p b u v hu
    exact hPatch p.1 (p.2,some b) u v.1 hu (mem_closedBall_zero_iff.mp v.2)

#print axioms cdxAstraV3B_actual_wall_and_donor_framed_disks
end Poincare4DModern.Core
