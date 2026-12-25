import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z3_ProtectedDonorDiskExpansion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y6_DisjointAmbientDiffeos4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y7_FiniteCapNormalWidths4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Use the same capped branch to reach the literal receiving radii at every flank. -/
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

private theorem flip_pair (σ : Bool) (u v : Euc2) :
    cdxAstraV3B_coordinateFlip 0 σ (euc2ProdToEuc4 (u,v)) =
      euc2ProdToEuc4 (tgReflX2D (!σ) u,v) := by
  cases σ <;> ext i <;> fin_cases i <;> rfl

/-- Every flank reaches past the canonical donor rim on a single immersed cap
per branch. The normal width is prescribed independently in each donor chart. The
source scale can be made smaller than an arbitrary positive requested limit. -/
theorem cdxAstraV3B_actual_expanded_donor_disks
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hBanks : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (width : S2BPuncIdx Sel → Bool → ℝ) (hwpos : ∀ p b, 0 < width p b)
    (hwle : ∀ p b, width p b ≤ 1/16) (θ₀ limit : S2BPuncIdx Sel → ℝ) (hlim : ∀ p, 0 < limit p) :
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
      ∀ (p : S2BPuncIdx Sel) (b : Bool) (u : Euc2) (v : ClosedD2), ‖u‖ ≤ 5/16 →
        (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1 + a p b • u,v.1)) =
          ((R b).torus p).torusMap (torusChordMap
            (euc2ProdToEuc4 (tgReflX2D (sgn p b) u,width p b • v.1))) := by
  classical
  obtain ⟨cut,hcut,hRooms⟩ := cdxAstraV3B_three_site_source_rooms limit hlim
  obtain ⟨C,s,w,σ,d,k,hs,hw,hd,_,_,_,_,_,hCenter,hFlank⟩ :=
    cdxAstraV3B_actual_wall_and_donor_framed_disks hCorner D R θ₀ cut (fun p => (hcut p).1)
  choose r hr hin hsep _ using hRooms s w hs hw
  let J x := Sel.P x × Bool
  let pidx x (i : J x) : S2BPuncIdx Sel := ⟨x,i.1⟩
  let c x (i : J x) := (w (pidx x i) (some i.2)).1
  let rad x (i : J x) := r x (i.1,some i.2)
  let Kobs := stage3WhitneyObstacle P Qv.Q.S.F'
  let F x (i : J x) := ((R i.2).torus (pidx x i)).torusMap ∘ torusChordMap
  let U x (i : J x) := F x i '' ball (0:Euc4) (1/2)
  let eps x (i : J x) := min (rad x i / 2) (min (d (pidx x i) (some i.2)) (k (pidx x i) (some i.2)))
  have eps_pos x (i : J x) : 0 < eps x i := lt_min (half_pos (hr x _)) (lt_min (hd _ _).1 (hd _ _).2.2.1)
  have data x (i : J x) := cdxAstraV3B_protected_donor_disk_expansion hCorner (R i.2) (pidx x i) (eps_pos x i)
  choose a Φ ha ha1 hsmall hAct hOut _ using fun x i => (data x i).2.2
  let scale x (i : J x) := (a x i * width (pidx x i) i.2) / k (pidx x i) (some i.2)
  have hscale x (i : J x) : 0 < scale x i := div_pos (mul_pos (ha x i) (hwpos _ _)) (hd _ _).2.2.1
  have hscale1 x (i : J x) : scale x i ≤ 1 := by
    apply (div_le_iff₀ (hd _ _).2.2.1).mpr
    have hm := (hsmall x i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    change a x i * (3/8) < k (pidx x i) (some i.2) at hm
    linarith [mul_le_mul_of_nonneg_left (hwle (pidx x i) i.2) (ha x i).le,ha x i]
  have inside x (i : J x) : ball (c x i) (rad x i) ⊆ OpenD2 := by
    intro z hz
    have h := hin x (i.1,some i.2)
    change ‖c x i‖ + 6*rad x i < G.r_col x at h
    have hn := mem_ball.mp hz
    rw [dist_eq_norm] at hn
    apply mem_ball_zero_iff.mpr
    linarith [norm_le_norm_sub_add z (c x i),hr x (i.1,some i.2),(G.hr_col x).2]
  have dis x : Pairwise fun i j : J x => Disjoint (ball (c x i) (rad x i)) (ball (c x j) (rad x j)) := by
    intro i j hij
    have hn : (i.1,some i.2) ≠ (j.1,some j.2) := by
      intro e
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
      exact hij (Prod.ext h₁ (Option.some.inj h₂))
    have h := hsep x hn
    apply ball_disjoint_ball
    change 6*rad x i + 6*rad x j < dist (c x i) (c x j) at h
    linarith [hr x (i.1,some i.2),hr x (j.1,some j.2)]
  choose T hSub hThin hOld using fun x => cdxAstraV3B_cap_with_normal_widths (C x) (c x) (rad x)
    (scale x) (fun i => hr x (i.1,some i.2)) (inside x) (dis x) (hscale x) (hscale1 x)
  have disU x : Pairwise fun i j : J x => Disjoint (U x i) (U x j) := by
    intro i j hij
    have hn : (i.2,pidx x i) ≠ (j.2,pidx x j) := by
      intro e
      have e' := congrArg (fun z : Bool × S2BPuncIdx Sel => z.2) e
      exact hij (Prod.ext (by simpa only [pidx,Sigma.mk.inj_iff,heq_eq_eq,true_and] using e') (congrArg Prod.fst e))
    exact (hBanks hn).mono (data x i).2.1 (data x j).2.1
  choose Ψ hOn hOff _ using fun x => cdxAstraV3B_combine_disjoint_ambient_diffeos
    (Φ x) (U x) (disU x) (hOut x)
  have hFix x (y : M) (hy : y ∈ Kobs ∪ v0AllCapBdy Qv) : Ψ x y = y :=
    hOff x y (fun h => by obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact disjoint_left.mp (data x i).1 hi hy)
  have hK x : Disjoint (Ψ x '' range (T x).disc.framing) Kobs := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ hk
    have he := (Ψ x).injective (hFix x _ (Or.inl hk))
    exact disjoint_left.mp (T x).disc.disjoint_K hy (he ▸ hk)
  let B x := (T x).mapDiffeoRel (Ψ x) (hK x)
    (fun q => hFix x _ (Or.inr (cdxSolV3B_parallelBdry_sub_allCapBdy (sep := sep) x ⟨q,rfl⟩)))
  refine ⟨B,s,fun p b => w p (some b),fun p b => !(σ p (some b)),fun p b => a p.1 (p.2,b),
    fun p => ⟨(hs p).1,(hs p).2.trans_le (hcut p).2⟩,fun p => (hw p).2,?_,?_,?_⟩
  · intro p b
    let i : J p.1 := (p.2,b)
    have hr' := (hsmall p.1 i).trans_le (min_le_left _ _)
    have hd' := (hsmall p.1 i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    change a p.1 i * (3/8) < d p (some b) at hd'
    change a p.1 i * (3/8) < rad p.1 i/2 at hr'
    have h := hin p.1 (p.2,some b)
    change ‖(w p (some b)).1‖ + 6*rad p.1 i < _ at h
    exact ⟨ha _ _,by linarith [(hd p (some b)).2.1,ha p.1 i],by linarith [ha p.1 i,hr p.1 (p.2,some b)]⟩
  · intro p
    refine ⟨k p none / 8,div_pos (hd _ _).2.2.1 (by norm_num),by linarith [(hd p none).2.2.2],?_⟩
    intro v
    have ho (i : J p.1) : rad p.1 i ≤ ‖p.2.1.1 - c p.1 i‖ := by
      have hn : (p.2,none) ≠ (i.1,some i.2) := by intro h; obtain ⟨_,h₂⟩ := Prod.mk.inj h; cases h₂
      have h := hsep p.1 hn
      change 6*r p.1 (p.2,none) + 6*rad p.1 i < dist (w p none).1 (c p.1 i) at h
      rw [(hw p).1,dist_eq_norm] at h
      linarith [hr p.1 (p.2,none),hr p.1 (i.1,some i.2)]
    have h := hCenter p 0 v (by simpa using (hd p none).1.le)
    have hc' : (C p.1).disc.framing (p.2.1,v) = swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
        (Real.arcsin (-(8*D.num.offset p))) (θ₀ p) (k p none/8) (WithLp.toLp 2 ![1,0,v.1 0,v.1 1]) := by
      rw [← (C p.1).disc.extMap_eq]; simpa [handleToEuc4] using h
    change Ψ p.1 ((T p.1).disc.framing (p.2.1,v)) = _
    refine (congrArg (fun y => Ψ p.1 y) ((hOld p.1 (p.2.1,v) ho).trans hc')).trans ?_
    let θ := Real.arcsin (-(8*D.num.offset p))
    have hp := div_pos (hd p none).2.2.1 (by norm_num : (0:ℝ)<8)
    obtain ⟨_,_,_,_,hwall⟩ := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner
      (cdxAstra25_partnerBase Sel p) (θ₀ := θ₀ p) (assigned_offset_angle (D.num.offset_bd p)).1
      hp.ne' (by rw [abs_of_pos hp]; linarith [(hd p none).2.2.2])
    exact hFix p.1 _ (Or.inr (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy
      ((hwall 1 0 v (by norm_num) (by norm_num) (by norm_num)).mpr
        ⟨rfl, by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]⟩)))
  · intro p b u v hu
    let i : J p.1 := (p.2,b)
    let z := euc2ProdToEuc4 (tgReflX2D (!(σ p (some b))) u,width p b • v.1)
    have hz : z ∈ closedBall (0:Euc4) (3/8) := by
      have hh := norm_euc2ProdToEuc4_sub_le (tgReflX2D (!(σ p (some b))) u) (width p b • v.1) 0 0
      rw [show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero,sub_zero,sub_zero,sub_zero,
        tgReflX2D_norm,norm_smul,Real.norm_of_nonneg (hwpos p b).le] at hh
      exact mem_closedBall_zero_iff.mpr (by change ‖z‖ ≤ _ at hh; linarith [mul_le_of_le_one_right (hwpos p b).le (mem_closedBall_zero_iff.mp v.2),hwle p b])
    have hau : ‖a p.1 i • u‖ ≤ a p.1 i * (3/8) := by
      rw [norm_smul,Real.norm_of_nonneg (ha _ _).le]
      exact mul_le_mul_of_nonneg_left (hu.trans (by norm_num)) (ha _ _).le
    have hr' := (hsmall p.1 i).trans_le (min_le_left _ _)
    have hd' := (hsmall p.1 i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hv : ‖scale p.1 i • v.1‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (hscale _ _).le]
      exact (mul_le_of_le_one_right (hscale _ _).le (mem_closedBall_zero_iff.mp v.2)).trans (hscale1 _ _)
    let v' : ClosedD2 := ⟨_,mem_closedBall_zero_iff.mpr hv⟩
    have hf := hFlank p b (a p.1 i • u) v' (hau.trans hd'.le)
    have he : cdxAstraV3B_coordinateFlip 0 (σ p (some b)) (euc2ProdToEuc4 (a p.1 i • u,k p (some b) • v'.1)) =
        a p.1 i • z := by
      have hk := (hd p (some b)).2.2.1.ne'
      have hvn : k p (some b) • v'.1 = a p.1 i • width p b • v.1 := by
        change k p (some b) • ((a p.1 i * width p b) / k p (some b)) • v.1 = _
        rw [smul_smul,smul_smul]; congr 1; field_simp
      rw [hvn,flip_pair]
      cases hsig : σ p (some b) <;> ext j <;> fin_cases j <;> simp [z, hsig,tgReflX2D,euc2ProdToEuc4]
    rw [he] at hf
    have hpre : F p.1 i (a p.1 i • z) ∈ U p.1 i := by
      refine ⟨_,mem_ball_zero_iff.mpr ?_,rfl⟩
      rw [norm_smul,Real.norm_of_nonneg (ha _ _).le]
      exact ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (ha _ _).le).trans
        (mul_le_of_le_one_left (by norm_num) (ha1 _ _))).trans_lt (by norm_num)
    change Ψ p.1 ((T p.1).disc.extMap _) = _
    have hthin := hThin p.1 i (c p.1 i + a p.1 i • u) v.1
      (by rw [add_sub_cancel_left]; exact hau.trans hr'.le)
    exact (congrArg (fun y => Ψ p.1 y) (hthin.trans hf)).trans
      ((hOn p.1 i _ hpre).trans (hAct p.1 i z hz))

#print axioms cdxAstraV3B_actual_expanded_donor_disks
end Poincare4DModern.Core
