import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z4_ActualExpandedDonorDisks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S5_AssignedMeridianHalfTurn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Turn the expanded framed cap towards the hole of each assigned donor. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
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



open private assigned_offset_angle from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

private theorem reflect_smul (b : Bool) (j : ℝ) (u : Euc2) :
    tgReflX2D b (j • u) = j • tgReflX2D b u := by
  cases b <;> ext i <;> fin_cases i <;> simp [tgReflX2D]

/-- At both flanks of every selected hit the outer source collar enters the
inner radial side of the assigned donor, with the first normal reflected.
The full central wall disk belongs to the same capped branch. -/
theorem cdxAstraV3B_actual_reversed_donor_collars
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hBanks : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (c : S2BPuncIdx Sel → Bool → ℝ) (hc0 : ∀ p b, 0 < c p b)
    (hc : ∀ p b, c p b ≤ 1/4) (θ₀ limit : S2BPuncIdx Sel → ℝ) (hlim : ∀ p, 0 < limit p) :
    ∃ (B : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Bool → ClosedD2)
      (sgn : S2BPuncIdx Sel → Bool → Bool) (a : S2BPuncIdx Sel → Bool → ℝ),
      (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p, (w p true).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p false).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ p b, 0 < a p b ∧ a p b * (5/16) < s p / 8 ∧ ‖(w p b).1‖ + a p b * (5/16) < G.r_col p.1) ∧
      (∀ p, ∃ e : ℝ, 0 < e ∧ e ≤ 1/4 ∧ ∀ v : ClosedD2,
        (B p.1).disc.framing (p.2.1,v) = swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
          (Real.arcsin (-(8*D.num.offset p))) (θ₀ p) e (WithLp.toLp 2 ![1,0,v.1 0,v.1 1])) ∧
      ∀ (p : S2BPuncIdx Sel) (b : Bool) (u : BoundaryS1) (v : ClosedD2) (j : ℝ),
        |j-c p b| ≤ c p b/8 →
          (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1 + a p b • (j • u.1),v.1)) =
            ((R b).torus p).torusMap (torusChordMap (euc2ProdToEuc4
              ((2*c p b-j) • tgReflX2D (sgn p b) u.1,(c p b/16) • tgReflX2D false v.1))) := by
  classical
  let width (p : S2BPuncIdx Sel) (b : Bool) := c p b / 16
  have hwidth p b : 0 < width p b := div_pos (hc0 p b) (by norm_num)
  obtain ⟨C,s,w,sgn,a,hs,hw,ha,hCenter,hFlank⟩ :=
    cdxAstraV3B_actual_expanded_donor_disks hCorner D R hBanks width hwidth
      (fun p b => by dsimp [width]; linarith [hc p b]) θ₀ limit hlim
  let J x := Sel.P x × Bool
  let pidx x (i : J x) : S2BPuncIdx Sel := ⟨x,i.1⟩
  let F x (i : J x) := ((R i.2).torus (pidx x i)).torusMap ∘ torusChordMap
  let U x (i : J x) := F x i '' ball (0:Euc4) (1/2)
  let Kobs := stage3WhitneyObstacle P Qv.Q.S.F'
  have data x (i : J x) := cdxAstraV3B_protected_donor_disk_expansion hCorner
    (R i.2) (pidx x i) (by norm_num : (0:ℝ)<1)
  have disU x : Pairwise fun i j : J x => Disjoint (U x i) (U x j) := by
    intro i j hij
    have hn : (i.2,pidx x i) ≠ (j.2,pidx x j) := by
      intro e
      have e' := congrArg (fun z : Bool × S2BPuncIdx Sel => z.2) e
      exact hij (Prod.ext (by simpa only [pidx,Sigma.mk.inj_iff,heq_eq_eq,true_and] using e')
        (congrArg Prod.fst e))
    exact (hBanks hn).mono (data x i).2.1 (data x j).2.1
  choose φ hOff' _ _ hTurn using fun x (i : J x) =>
    cdxAstraV3B_assigned_meridian_half_turn (R i.2) (pidx x i)
      (div_pos (hc0 (pidx x i) i.2) (by norm_num : (0:ℝ)<4))
      (by linarith [hc0 (pidx x i) i.2]) (hc (pidx x i) i.2)
  choose Ψ hOn hOff _ using fun x => cdxAstraV3B_combine_disjoint_ambient_diffeos
    (φ x) (U x) (disU x) (hOff' x)
  have hFix x (y : M) (hy : y ∈ Kobs ∪ v0AllCapBdy Qv) : Ψ x y = y :=
    hOff x y (fun h => by obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact disjoint_left.mp (data x i).1 hi hy)
  have hK x : Disjoint (Ψ x '' range (C x).disc.framing) Kobs := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ hk
    have he := (Ψ x).injective (hFix x _ (Or.inl hk))
    exact disjoint_left.mp (C x).disc.disjoint_K hy (he ▸ hk)
  let B x := (C x).mapDiffeoRel (Ψ x) (hK x)
    (fun q => hFix x _ (Or.inr (cdxSolV3B_parallelBdry_sub_allCapBdy (sep := sep) x ⟨q,rfl⟩)))
  refine ⟨B,s,w,sgn,a,hs,hw,ha,?_,?_⟩
  · intro p
    obtain ⟨e,he,he',h⟩ := hCenter p
    refine ⟨e,he,he',?_⟩
    intro v
    change Ψ p.1 ((C p.1).disc.framing (p.2.1,v)) = _
    rw [h v]
    let θ := Real.arcsin (-(8*D.num.offset p))
    obtain ⟨_,_,_,_,hwall⟩ := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner
      (cdxAstra25_partnerBase Sel p) (θ₀ := θ₀ p) (assigned_offset_angle (D.num.offset_bd p)).1
      he.ne' (by rw [abs_of_pos he]; exact he')
    exact hFix p.1 _ (Or.inr (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy
      ((hwall 1 0 v (by norm_num) (by norm_num) (by norm_num)).mpr
        ⟨rfl, by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]⟩)))
  · intro p b u v j hj
    let i : J p.1 := (p.2,b)
    let θ : BoundaryS1 := ⟨tgReflX2D (sgn p b) u.1,
      mem_sphere_zero_iff_norm.mpr ((tgReflX2D_norm _ _).trans (mem_sphere_zero_iff_norm.mp u.2))⟩
    let z := euc2ProdToEuc4 (j • θ.1,width p b • v.1)
    have hj' : 0 < j := by linarith [(abs_le.mp hj).1,hc0 p b]
    have hj'' : j ≤ 5/16 := by linarith [(abs_le.mp hj).2,hc p b]
    have hrad (f : BoundaryS1) : ‖j • f.1‖ = j := by
      rw [norm_smul,Real.norm_of_nonneg hj'.le,mem_sphere_zero_iff_norm.mp f.2,mul_one]
    have hv : ‖width p b • v.1‖ ≤ width p b := by
      rw [norm_smul,Real.norm_of_nonneg (hwidth p b).le]
      exact mul_le_of_le_one_right (hwidth p b).le (mem_closedBall_zero_iff.mp v.2)
    have hzu : F p.1 i z ∈ U p.1 i := by
      refine ⟨z,mem_ball_zero_iff.mpr ?_,rfl⟩
      have hn := norm_euc2ProdToEuc4_sub_le (j • θ.1) (width p b • v.1) 0 0
      rw [show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero,
        sub_zero,sub_zero,sub_zero,hrad θ] at hn
      change ‖z‖ ≤ _ at hn
      dsimp [width] at hv
      linarith [hc p b]
    have hf := hFlank p b (j • u.1) v ((hrad u).le.trans hj'')
    rw [reflect_smul] at hf
    change Ψ p.1 ((C p.1).disc.extMap _) = _
    rw [hf]
    change Ψ p.1 (F p.1 i z) = _
    rw [hOn p.1 i _ hzu]
    have hr : |j-c p b| ≤ (c p b/4)/2 := by linarith
    have hv' : ‖width p b • v.1‖ ≤ (c p b/4)/2 := by
      dsimp [width] at hv
      linarith [hc0 p b]
    have h := hTurn p.1 i j θ (width p b • v.1) hr hv'
    rw [reflect_smul] at h
    exact h

#print axioms cdxAstraV3B_actual_reversed_donor_collars
end Poincare4DModern.Core
