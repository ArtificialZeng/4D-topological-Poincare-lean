import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

/-! A framed wall disk ending strictly inside the true contact segment
has further wall hits arbitrarily near its positive tangential endpoint. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- For tangential slope `a`, the necessary clearance threshold is
`(a*d)^2 + sin θ ^ 2 ≥ 1`. Below that threshold, wall hits occur at
interior normal parameters arbitrarily close to the positive rim point
and strictly outside the prescribed closed disk. -/
theorem cdxAstraV3B_wall_hits_beyond_framed_disk
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K L : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    (l : Qv.Q.S.κ) {θ θ₀ e d a : ℝ} (c : Euc2) (σ : Bool)
    (hθ : |θ| ≤ 3/4) (he0 : e ≠ 0) (he : |e| ≤ 1/4)
    (hd : 0 < d) (ha : 0 < a) (hEnd : (a*d)^2 + Real.sin θ ^ 2 < 1)
    (hInt : c + (WithLp.toLp 2 ![0,d] : Euc2) ∈ OpenD2)
    (patch : ∀ (u : Euc2) (v : ClosedD2), ‖u‖ ≤ d →
      C.disc.extMap (euc2ProdToEuc4 (c+u,v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![1+(if σ then -(u 0) else u 0),a*(u 1),v.1 0,v.1 1])) :
    ∀ ε : ℝ, 0 < ε → ∃ (x : Euc2) (v : ClosedD2),
      x ∈ OpenD2 ∧ v.1 ∈ OpenD2 ∧
      dist x (c + (WithLp.toLp 2 ![0,d] : Euc2)) < ε ∧ d < ‖x-c‖ ∧
      C.disc.extMap (euc2ProdToEuc4 (x,v.1)) ∈ v6StepDKbB Qv := by
  intro ε hε
  let tip : Euc2 := WithLp.toLp 2 ![0,d]
  let ray (t : ℝ) : Euc4 := WithLp.toLp 2 ![1,t,0,0]
  let f := swCaseAAltRealWallChart Qv l θ θ₀ e
  obtain ⟨hf,_,hinj,_,hwall⟩ := sub24Seal06_realWallChart_regular_embedding
    Qv hLift hCorner l (θ₀ := θ₀) hθ he0 he
  let fst : Euc4 → Euc2 := euc4FstCLM
  let snd : Euc4 → Euc2 := euc4SndCLM
  let coords (z : Euc4) : Euc4 := WithLp.toLp 2
    ![1+(if σ then -((fst z-c) 0) else (fst z-c) 0),a*((fst z-c) 1),(snd z) 0,(snd z) 1]
  have hcoords : Continuous coords := by
    have hp (i : Fin 2) : Continuous (fun z : Euc4 => (fst z-c) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (euc4FstCLM.continuous.sub continuous_const)
    have hn (i : Fin 2) : Continuous (fun z : Euc4 => (snd z) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4SndCLM.continuous
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · cases σ
      · exact continuous_const.add (hp 0)
      · exact continuous_const.add (hp 0).neg
    · exact continuous_const.mul (hp 1)
    · exact hn 0
    · exact hn 1
  have hray : Continuous ray := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  let q : StandardHandle := (⟨c+tip,ball_subset_closedBall hInt⟩,⟨0,mem_closedBall_self zero_le_one⟩)
  have htip : ‖tip‖ = d := by
    have hsq : ‖tip‖^2 = d^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [tip,Real.norm_eq_abs]
    nlinarith [norm_nonneg tip]
  have hhit : C.disc.extMap (handleToEuc4 q) = f (ray (a*d)) := by
    have h := patch tip (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) htip.le
    simpa [handleToEuc4,q,tip,ray,f] using h
  have hEnd' : |a*d| < 2 := by
    rw [abs_of_pos (mul_pos ha hd)]
    nlinarith [sq_nonneg (Real.sin θ)]
  have hRayBox : ray (a*d) ∈ sub24Seal06WallBox := by
    exact ⟨by norm_num [ray],by norm_num [ray],hEnd',by norm_num [ray],by norm_num [ray]⟩
  have hCq : coords (handleToEuc4 q) = ray (a*d) := by
    change coords (euc2ProdToEuc4 (c+tip,0)) = _
    ext i
    fin_cases i <;> simp [coords,ray,fst,snd,euc4FstCLM,euc4SndCLM,
      euc4ToEuc2Prod_euc2ProdToEuc4,tip]
  obtain ⟨U,hU,hDom,hBij⟩ := C.exists_open_bij_nhds
  let V := U ∩ (fst ⁻¹' (OpenD2 ∩ ball (c+tip) ε) ∩ snd ⁻¹' OpenD2 ∩ coords ⁻¹' sub24Seal06WallBox)
  have hV : IsOpen V :=
    hU.inter ((((isOpen_ball.inter isOpen_ball).preimage euc4FstCLM.continuous).inter
      (isOpen_ball.preimage euc4SndCLM.continuous)).inter (sub24Seal06WallBox_isOpen.preimage hcoords))
  have hqV : handleToEuc4 q ∈ V := by
    have hfst : fst (handleToEuc4 q) = c+tip :=
      congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (c+tip,0))
    have hsnd : snd (handleToEuc4 q) = 0 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (c+tip,0))
    refine ⟨hDom ⟨q,mem_univ _,rfl⟩,?_⟩
    change ((fst (handleToEuc4 q) ∈ OpenD2 ∧ fst (handleToEuc4 q) ∈ ball (c+tip) ε) ∧
      snd (handleToEuc4 q) ∈ OpenD2) ∧ coords (handleToEuc4 q) ∈ sub24Seal06WallBox
    rw [hfst,hsnd,hCq]
    exact ⟨⟨⟨hInt,mem_ball_self hε⟩,mem_ball_self zero_lt_one⟩,hRayBox⟩
  have hopen : IsOpen (C.disc.extMap '' V) := (s31c_isOpen_image_and_locInj_of_bij_fderiv
    hV C.disc.contMDiff_extMap.contMDiffOn (fun z hz => hBij z hz.1)).1
  have hcont : ContinuousAt (f ∘ ray) (a*d) := (hf.continuousOn.continuousAt
    (sub24Seal06WallBox_isOpen.mem_nhds hRayBox)).comp hray.continuousAt
  have hEvt : ∀ᶠ t in 𝓝 (a*d), f (ray t) ∈ C.disc.extMap '' V ∧
      ray t ∈ sub24Seal06WallBox ∧ t^2 + Real.sin θ ^ 2 < 1 := by
    apply Filter.Eventually.and (hcont.preimage_mem_nhds
      (hopen.mem_nhds (show f (ray (a*d)) ∈ C.disc.extMap '' V from ⟨_,hqV,hhit⟩)))
    exact Filter.Eventually.and ((sub24Seal06WallBox_isOpen.preimage hray).mem_nhds hRayBox)
      ((isOpen_lt ((continuous_id.pow 2).add continuous_const) continuous_const).mem_nhds hEnd)
  obtain ⟨r',hr',hBall⟩ := Metric.mem_nhds_iff.mp hEvt
  let t := a*d + r'/2
  have ht : a*d < t := by dsimp [t]; linarith
  have htB : t ∈ ball (a*d) r' := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht)]
    dsimp [t]; linarith
  obtain ⟨⟨z,hzV,hz⟩,hBox,hWt⟩ := hBall htB
  let x := fst z
  let v : ClosedD2 := ⟨snd z,ball_subset_closedBall hzV.2.1.2⟩
  have hzEq : euc2ProdToEuc4 (x,v.1) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  refine ⟨x,v,hzV.2.1.1.1,hzV.2.1.2,hzV.2.1.1.2,?_,?_⟩
  · by_contra! hh
    have heq := patch (x-c) v hh
    rw [show c + (x-c) = x by abel,hzEq,hz] at heq
    have hcode : ray t = coords z := hinj hBox hzV.2.2 heq
    have h1 : t = a*((x-c) 1) := congrArg (fun w : Euc4 => w 1) hcode
    have hb : |(x-c) 1| ≤ ‖x-c‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x-c) 1
    exact ht.not_ge (h1 ▸ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb.trans hh)) ha.le)
  · rw [hzEq,hz]
    let n : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
    exact (hwall 1 t n (by norm_num) (by norm_num) hBox.2.2.1.le).mpr ⟨rfl,hWt.le⟩

open private assigned_offset_angle from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

/-- At every actual selected crossing, the scale and positive-flank bounds in
`cdxAstraV3B_actual_wall_and_donor_framed_disks` put the positive rim strictly
inside the contact segment. The conclusion applies to every cap carrying
that wall-disk formula, using the positive source flank to locate the rim. -/
theorem cdxAstraV3B_actual_wall_disk_has_exterior_hits
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift} {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} (D : CdxAstraV3BDonorFamily Sel)
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (p : S2BPuncIdx Sel) (C : SmoothCap4D (s2bParBdry (hG_eq := sep.hG_eq) p.1))
    (σ : Bool) {s d k θ₀ : ℝ} (hs : 0 < s) (hd : 0 < d) (hds : d ≤ s/8)
    (hk : 0 < k) (hk1 : k ≤ 1)
    (hplus : p.2.1.1 + s • (WithLp.toLp 2 ![0,1] : Euc2) ∈ ClosedD2)
    (patch : ∀ (u : Euc2) (v : ClosedD2), ‖u‖ ≤ d →
      C.disc.extMap (euc2ProdToEuc4 (p.2.1.1+u,v.1)) =
        swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
          (Real.arcsin (-(8*D.num.offset p))) θ₀ (k/8)
          (WithLp.toLp 2 ![1+(if σ then -(u 0) else u 0),u 1,v.1 0,v.1 1])) :
    ∀ ε : ℝ, 0 < ε → ∃ (x : Euc2) (v : ClosedD2),
      x ∈ OpenD2 ∧ v.1 ∈ OpenD2 ∧
      dist x (p.2.1.1 + (WithLp.toLp 2 ![0,d] : Euc2)) < ε ∧ d < ‖x-p.2.1.1‖ ∧
      C.disc.extMap (euc2ProdToEuc4 (x,v.1)) ∈ v6StepDKbB Qv := by
  let c := p.2.1.1
  let dir : Euc2 := WithLp.toLp 2 ![0,1]
  have hc : ‖c‖ < 1 := (Sel.P_lt_rcol p.1 _ p.2.2).trans (G.hr_col p.1).2
  have hp : ‖c+s • dir‖ ≤ 1 := mem_closedBall_zero_iff.mp hplus
  have hdir : ‖dir‖ = 1 := by
    have hsq : ‖dir‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; norm_num [dir]
    nlinarith [norm_nonneg dir]
  have hs2 : s ≤ 2 := by
    have h := norm_sub_le (c+s • dir) c
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le,hdir,mul_one] at h
    linarith
  let weight := d/s
  have hw : 0 < weight := div_pos hd hs
  have hw1 : weight < 1 := (div_lt_one hs).mpr (by linarith)
  have hTip : (WithLp.toLp 2 ![0,d] : Euc2) = d • dir := by
    ext i
    fin_cases i <;> simp [dir]
  have hcombo : c + (WithLp.toLp 2 ![0,d] : Euc2) =
      (1-weight) • c + weight • (c+s • dir) := by
    rw [hTip,smul_add,smul_smul,sub_smul,one_smul,show weight*s=d from div_mul_cancel₀ d hs.ne']
    abel
  have hInt : c + (WithLp.toLp 2 ![0,d] : Euc2) ∈ OpenD2 := by
    apply mem_ball_zero_iff.mpr
    rw [hcombo]
    calc
      _ ≤ ‖(1-weight) • c‖ + ‖weight • (c+s • dir)‖ := norm_add_le _ _
      _ = (1-weight) * ‖c‖ + weight * ‖c+s • dir‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-weight),
          Real.norm_of_nonneg hw.le]
      _ < (1-weight)*1 + weight*1 := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hc (by linarith)) (mul_le_mul_of_nonneg_left hp hw.le)
      _ = 1 := by ring
  obtain ⟨hθ,hSin⟩ := assigned_offset_angle (D.num.offset_bd p)
  have hsin := extra05E_abs_neg_eight_le_half (D.num.offset_bd p)
  apply cdxAstraV3B_wall_hits_beyond_framed_disk Qv hLift hCorner C
    (cdxAstra25_partnerBase Sel p) (θ₀ := θ₀) (e := k/8) c σ hθ (by positivity)
    (by rw [abs_of_pos (by positivity : 0 < k/8)]; linarith)
    hd (a := 1) zero_lt_one _ hInt
  · simpa only [one_mul] using patch
  · rw [one_mul,hSin,← sq_abs (-(8*D.num.offset p))]
    nlinarith [mul_self_le_mul_self (abs_nonneg _) hsin,
      mul_self_le_mul_self hd.le (by linarith : d ≤ 1/4)]

#print axioms cdxAstraV3B_actual_wall_disk_has_exterior_hits
#print axioms cdxAstraV3B_wall_hits_beyond_framed_disk
end Poincare4DModern.Core
