import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_07_EmptyBandRealWallDocks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01D_SimultaneousFreshWallPatchRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_14_FullDockGermExpansion4D

/-! A full signed-wall segment, including its two true endpoint
neighborhoods, can be reserved away from the original generic core family.
The earlier center rooms only reserve a small tangential interval.
Here the prescribed entire segment is held fixed while the radial and
normal widths and the excess flank distance are chosen uniformly. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

private def pack (a b c d : ℝ) : Euc4 := WithLp.toLp 2 ![a,b,c,d]

private theorem pack_continuous : Continuous (fun w : ℝ => pack 1 w 0 0) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

/-- A compact straight segment of a coordinate space admits a positive
rectangular reserve in any open neighborhood. Unlike a point reserve,
the extremal tangential coordinate exceeds the segment endpoint. -/
theorem cdxSolV3B_segment_rectangular_reserve
    {U : Set Euc4} (hU : IsOpen U) {L : ℝ} (hL : 0 ≤ L)
    (hSeg : ∀ w : ℝ, |w| ≤ L → pack 1 w 0 0 ∈ U)
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < d₀ ∧ δ < 1/4 ∧
      ∀ x w n₀ n₁ : ℝ, |x-1| ≤ δ → |w| ≤ L+δ → |n₀| ≤ δ → |n₁| ≤ δ →
        pack x w n₀ n₁ ∈ U := by
  let S := (fun w : ℝ => pack 1 w 0 0) '' Icc (-L) L
  have hS : IsCompact S := isCompact_Icc.image pack_continuous
  have hSub : S ⊆ U := by
    rintro _ ⟨w,hw,rfl⟩
    exact hSeg w (abs_le.mpr hw)
  obtain ⟨a,ha,hA⟩ := hS.exists_thickening_subset_open hU hSub
  let δ := min (a/4) (min (d₀/2) (1/8))
  have hd : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hda : δ ≤ a/4 := min_le_left _ _
  have hdd : δ < d₀ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd₀))
  have hδ4 : δ < 1/4 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨δ,hd,hdd,hδ4,?_⟩
  intro x w n₀ n₁ hx hw hn₀ hn₁
  let w' := max (-L) (min L w)
  have hwl : -L ≤ w' := le_max_left _ _
  have hwu : w' ≤ L := max_le (by linarith) (min_le_left _ _)
  have hww : |w - w'| ≤ δ := by
    have hwa := abs_le.mp hw
    by_cases h : w ≤ L
    · by_cases h' : -L ≤ w
      · simp [w',min_eq_right h,max_eq_right h',hd.le]
      · rw [show w' = -L by simp [w',min_eq_right h,max_eq_left (le_of_not_ge h')]]
        exact abs_le.mpr ⟨by linarith [hwa.1],by linarith [not_le.mp h']⟩
    · rw [show w' = L by simp [w',min_eq_left (le_of_not_ge h),max_eq_right (by linarith : -L ≤ L)]]
      exact abs_le.mpr ⟨by linarith [not_le.mp h],by linarith [hwa.2]⟩
  let z := pack x w n₀ n₁
  let z' := pack 1 w' 0 0
  have he (i : Fin 4) : |(z-z') i| ≤ δ := by
    fin_cases i
    · exact hx
    · exact hww
    · simpa [z,z',pack] using hn₀
    · simpa [z,z',pack] using hn₁
  have hs (i : Fin 4) : ((z-z') i)^2 ≤ δ^2 := by
    rw [← sq_abs]; nlinarith [he i,abs_nonneg ((z-z') i)]
  have hn : ‖z-z'‖ ≤ 2*δ := by
    have hsq : ‖z-z'‖^2 ≤ 4*δ^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
      simp only [Real.norm_eq_abs,sq_abs]
      linarith [hs 0,hs 1,hs 2,hs 3]
    nlinarith [norm_nonneg (z-z')]
  apply hA
  exact mem_thickening_iff.mpr ⟨z',⟨w',⟨hwl,hwu⟩,rfl⟩,by rw [dist_eq_norm]; linarith⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient
    (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Control local finiteness makes the entire original core union closed. -/
theorem cdxSolV3B_original_generic_coreUnion_closed :
    IsClosed (⋃ x, Set.range (G.C x).disc.core) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  exact (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
    fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed

/-- The whole B wall, away from Stage 1, is disjoint from all original
generic core sheets, including cores of zero-puncture branches.
Only the original attaching boundaries required the Stage-1 guard. -/
theorem cdxSolV3B_actual_fullWall_off_generic_cores
    {m : M} (hm : m ∈ v6StepDKbB Qv)
    (hStage : ∀ k, m ∉ (S1.T k).stage.toThickened.thickening) :
    m ∉ (⋃ x, Set.range (G.C x).disc.core) := by
  intro hm'
  obtain ⟨x,u,hu⟩ := Set.mem_iUnion.mp hm'
  by_cases hi : ‖u.1‖ < 1
  · exact cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) x u hi (hu.symm ▸ hm)
  · have hn : ‖u.1‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hi)
    let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hn⟩
    have he : (G.C x).disc.core u = (s2bParBdry x).map q := (G.C x).disc.agrees_boundary q
    have hsub : Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := by
      rcases x with ⟨k,⟨j | j,h⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j
      · exact (S1.T k).stage.toThickened.basisB_subset j
    exact hStage x.1 (hsub ⟨q,he.symm.trans hu⟩)

/-- Every selected crossing receives an empty-band full wall dock avoiding
all original generic cores, in addition to the static Stage-1 and round-one
obstacles. Its excess tangential width is strictly greater than the true
segment half-length, so the two terminal rims have genuine clear rooms.
This is a simultaneous target-room construction, not a moved-cap theorem. -/
theorem cdxSolV3B_actual_fullWall_segment_rooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hExtra : SwM1DonorSepExtra sep)
    (α_forb : Qv.Q.S.κ → ℝ) (hαforb : ∀ l, 0 < α_forb l) :
    let θ₀ := swarmParBeta + Real.pi
    ∃ (α e δ L : S2BPuncIdx Sel → ℝ) (W : S2BPuncIdx Sel → Set M),
      (∀ p, 0 < α p ∧ α p ≤ 1/200 ∧ 0 < e p ∧ e p ≤ 1/4 ∧
        0 < δ p ∧ δ p < 1/4 ∧
        L p = Real.sqrt (1 - Real.sin (Real.arcsin (-(8*α p)))^2)) ∧
      Pairwise (Disjoint on W) ∧ LocallyFinite W ∧
      (∀ p, IsCompact (W p) ∧ W p ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.imgBall) ∧
      (∀ p, Disjoint (W p) (sub24Seal07AllDockObstacles sep ∪
        ⋃ x, Set.range (G.C x).disc.core)) ∧
      (∀ p m sgn a v, 0 < a → a ≤ 1/200 → ∀ (hv0 : 0 < v), v ≤ a/8 →
        ∀ (ha16 : |a| ≤ 1/16) (hv32 : v ≤ 1/32),
        (m = cdxAstra25_partnerBase Sel p → α_forb m ≤ a) →
        Disjoint (W p) ((SwarmV5.swarmLiftParTorus Qv hLift m sgn ha16 hv0 hv32).torusMap '' swarmFullThickTorus4D)) ∧
      ∀ p (x w : ℝ) (n : ClosedD2), |x-1| ≤ δ p → |w| ≤ L p+δ p →
        let z := swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
          (Real.arcsin (-(8*α p))) θ₀ (e p) (pack x w (n.1 0) (n.1 1))
        z ∈ W p ∧
        (z ∈ v6StepDKbB Qv ↔ x = 1 ∧ w^2 + Real.sin (Real.arcsin (-(8*α p)))^2 ≤ 1) := by
  classical
  intro θ₀
  let lab := cdxAstra25_partnerBase Sel
  obtain ⟨α,e,d,hα,he,hd,hPW,hLF,hImg,hObs,hDonor,hIff⟩ :=
    sub24Seal07_exists_simultaneous_emptyBand_realWallDocks hFull hClear hExtra lab
      (partnerBase_finite Sel) α_forb hαforb (fun _ => θ₀)
      (fun _ => sub24Seal07_antipodalAngle_clear) (fun _ => false)
  let θ (p : S2BPuncIdx Sel) := Real.arcsin (-(8*α p))
  let F (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv (lab p) (θ p) θ₀ (e p)
  let B (p : S2BPuncIdx Sel) := F p '' sub24Seal07Box (d p)
  let Ccore := ⋃ x, Set.range (G.C x).disc.core
  let L (p : S2BPuncIdx Sel) := Real.sqrt (1 - Real.sin (θ p)^2)
  have hSin (p : S2BPuncIdx Sel) : Real.sin (θ p) = -(8*α p) :=
    Real.sin_arcsin (by linarith [(hα p).2]) (by linarith [(hα p).1])
  have hθ (p : S2BPuncIdx Sel) : |θ p| ≤ 3/4 := by
    have hsin : (1/2 : ℝ) < Real.sin (3/4) := by
      linarith [Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<3/4)]
    have hpi := Real.pi_gt_three
    have ht : θ p ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩
    apply abs_le.mpr
    constructor
    · by_contra! h
      have z := Real.strictMonoOn_sin ht (show -(3/4:ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩) h
      rw [hSin,Real.sin_neg] at z
      linarith [(hα p).2]
    · by_contra! h
      have z := Real.strictMonoOn_sin (show (3/4:ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩) ht h
      rw [hSin] at z
      linarith [(hα p).1]
  have hepos (p) : 0 < e p := by rw [he p]; exact half_pos (hα p).1
  have hebd (p) : |e p| ≤ 1/4 := by
    rw [abs_of_pos (hepos p),he p]
    change α p / 2 ≤ 1/4
    linarith [(hα p).2]
  have hL (p) : 0 ≤ L p := Real.sqrt_nonneg _
  have hLsq (p) : L p ^ 2 = 1 - Real.sin (θ p)^2 := by
    apply Real.sq_sqrt
    nlinarith [Real.abs_sin_le_one (θ p),abs_nonneg (Real.sin (θ p)),
      sq_abs (Real.sin (θ p))]
  have hLu (p) : L p ≤ 1 := by nlinarith [hLsq p,hL p,sq_nonneg (Real.sin (θ p))]
  have hreg (p) := sub24Seal06_realWallChart_regular_embedding Qv hLift
    hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (lab p) (θ₀ := θ₀)
    (hθ p) (hepos p).ne' (hebd p)
  have hSeg (p : S2BPuncIdx Sel) (w : ℝ) (hw : |w| ≤ L p) :
      pack 1 w 0 0 ∈ sub24Seal06WallBox ∩ (F p) ⁻¹' Ccoreᶜ := by
    have hw1 := hw.trans (hLu p)
    have hb : pack 1 w 0 0 ∈ sub24Seal07Box (d p) := by
      refine ⟨?_,hw1.trans (by norm_num),?_⟩
      · change |1-1| ≤ d p; simpa using (hd p).1.le
      · apply mem_closedBall_zero_iff.mpr
        change ‖(WithLp.toLp 2 ![(0:ℝ),0] : Euc2)‖ ≤ 1
        have hz : (WithLp.toLp 2 ![(0:ℝ),0] : Euc2) = 0 := by ext i; fin_cases i <;> rfl
        simp [hz]
    have hwall : F p (pack 1 w 0 0) ∈ v6StepDKbB Qv := by
      let n : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
      apply (hIff p 1 w n (by simpa using (hd p).1.le) (hw1.trans (by norm_num))).mpr
      refine ⟨rfl,?_⟩
      nlinarith [hLsq p,hL p,abs_nonneg w,sq_abs w]
    have hstage (k : Qv.Q.S.κ) : F p (pack 1 w 0 0) ∉ (S1.T k).stage.toThickened.thickening := by
      intro hk
      exact disjoint_left.mp (hObs p) (show F p (pack 1 w 0 0) ∈ B p from ⟨_,hb,rfl⟩)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,hk⟩))))))
    refine ⟨?_,cdxSolV3B_actual_fullWall_off_generic_cores (G := G) hwall hstage⟩
    refine ⟨by norm_num [pack],by norm_num [pack],hw1.trans_lt (by norm_num),by norm_num [pack],by norm_num [pack]⟩
  have room (p : S2BPuncIdx Sel) :=
    cdxSolV3B_segment_rectangular_reserve
      ((hreg p).1.continuousOn.isOpen_inter_preimage sub24Seal06WallBox_isOpen
        (cdxSolV3B_original_generic_coreUnion_closed (G := G)).isOpen_compl)
      (hL p) (hSeg p) (hd p).1
  choose δ hδ hδd hδ4 hRoom using room
  let Zp (p : S2BPuncIdx Sel) : Set Euc4 :=
    {z | |z 0-1| ≤ δ p ∧ |z 1| ≤ L p+δ p ∧ |z 2| ≤ δ p ∧ |z 3| ≤ δ p}
  let W (p : S2BPuncIdx Sel) := F p '' Zp p
  have hWsub (p : S2BPuncIdx Sel) : W p ⊆ B p := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z,⟨hz.1.trans (hδd p).le,by linarith [hz.2.1,hLu p,hδ4 p],?_⟩,rfl⟩
    rw [mem_closedBall_zero_iff]
    have hs (i : Fin 2) : ((WithLp.toLp 2 ![z 2,z 3] : Euc2) i)^2 ≤ (δ p)^2 := by
      fin_cases i
      · change (z 2)^2 ≤ (δ p)^2
        rw [← sq_abs]; nlinarith [hz.2.2.1,abs_nonneg (z 2)]
      · change (z 3)^2 ≤ (δ p)^2
        rw [← sq_abs]; nlinarith [hz.2.2.2,abs_nonneg (z 3)]
    have hn : ‖(WithLp.toLp 2 ![z 2,z 3] : Euc2)‖^2 ≤ 2*(δ p)^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp only [Real.norm_eq_abs,sq_abs]; linarith [hs 0,hs 1]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![z 2,z 3] : Euc2),hδ4 p,hδ p]
  have hZroom (p : S2BPuncIdx Sel) : Zp p ⊆ sub24Seal06WallBox := by
    intro z hz
    have eq : pack (z 0) (z 1) (z 2) (z 3) = z := by ext i; fin_cases i <;> rfl
    have h := hRoom p (z 0) (z 1) (z 2) (z 3) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    rw [eq] at h
    exact h.1
  have hZcompact (p : S2BPuncIdx Sel) : IsCompact (Zp p) := by
    have hproj (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hclosed : IsClosed (Zp p) := (isClosed_le ((hproj 0).sub continuous_const).abs continuous_const).inter
      ((isClosed_le (hproj 1).abs continuous_const).inter
        ((isClosed_le (hproj 2).abs continuous_const).inter (isClosed_le (hproj 3).abs continuous_const)))
    apply (isCompact_closedBall (0:Euc4) 4).of_isClosed_subset hclosed
    intro z hz
    have hbox := hZroom p hz
    have habs (i : Fin 4) : |z i| ≤ 2 := by
      fin_cases i
      · exact (abs_of_pos hbox.1).trans_le (hbox.2.1.le.trans (by norm_num))
      · exact hbox.2.2.1.le
      · exact hbox.2.2.2.1.le.trans (by norm_num)
      · exact hbox.2.2.2.2.le.trans (by norm_num)
    have hs (i : Fin 4) : (z i)^2 ≤ 4 := by
      rw [← sq_abs]; nlinarith [habs i,abs_nonneg (z i)]
    apply mem_closedBall_zero_iff.mpr
    have hsq : ‖z‖^2 ≤ 16 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
      simp only [Real.norm_eq_abs,sq_abs]; linarith [hs 0,hs 1,hs 2,hs 3]
    nlinarith [norm_nonneg z]
  refine ⟨α,fun p => e p*δ p,δ,L,W,?_,fun p q hpq => (hPW hpq).mono (hWsub p) (hWsub q),
    hLF.subset hWsub,fun p => ⟨(hZcompact p).image_of_continuousOn
      ((hreg p).1.continuousOn.mono (hZroom p)),(hWsub p).trans (hImg p)⟩,?_,?_,?_⟩
  · intro p
    exact ⟨(hα p).1,(hα p).2,mul_pos (hepos p) (hδ p),
      (mul_le_of_le_one_right (hepos p).le (by linarith [hδ4 p])).trans (abs_of_pos (hepos p) ▸ hebd p),
      hδ p,hδ4 p,rfl⟩
  · intro p
    refine disjoint_union_right.mpr ⟨(hObs p).mono_left (hWsub p),?_⟩
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hcore
    have eq : pack (z 0) (z 1) (z 2) (z 3) = z := by ext i; fin_cases i <;> rfl
    have h := hRoom p (z 0) (z 1) (z 2) (z 3) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    rw [eq] at h
    exact h.2 hcore
  · intro p m sgn a v ha ha' hv hv' ha16 hv32 hf
    exact (hDonor p m sgn a v ha ha' hv hv' ha16 hv32 hf).mono_left (hWsub p)
  · intro p x w n hx hw z
    have hn (i : Fin 2) : |n.1 i| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 i).trans (mem_closedBall_zero_iff.mp n.2)
    have hs (i : Fin 2) : |δ p*n.1 i| ≤ δ p := by
      rw [abs_mul,abs_of_pos (hδ p)]
      exact mul_le_of_le_one_right (hδ p).le (hn i)
    have hm : pack x w (δ p*n.1 0) (δ p*n.1 1) ∈ Zp p := ⟨hx,hw,hs 0,hs 1⟩
    have heq : F p (pack x w (δ p*n.1 0) (δ p*n.1 1)) = z :=
      swFPatch_realWallChart_scale_e Qv (lab p) (θ p) θ₀ (e p) (δ p) x w (n.1 0) (n.1 1)
    refine ⟨⟨_,hm,heq⟩,?_⟩
    have he' : |e p*δ p| ≤ 1/4 := by
      rw [abs_of_pos (mul_pos (hepos p) (hδ p))]
      exact (mul_le_of_le_one_right (hepos p).le (by linarith [hδ4 p])).trans (abs_of_pos (hepos p) ▸ hebd p)
    exact swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (lab p) (hθ p) he'
      (by linarith [(abs_le.mp hx).1,hδ4 p]) (by linarith [(abs_le.mp hx).2,hδ4 p])
      (by linarith [hw,hLu p,hδ4 p]) n

#print axioms cdxSolV3B_segment_rectangular_reserve
#print axioms cdxSolV3B_original_generic_coreUnion_closed
#print axioms cdxSolV3B_actual_fullWall_off_generic_cores
#print axioms cdxSolV3B_actual_fullWall_segment_rooms

end Poincare4DModern.Core
