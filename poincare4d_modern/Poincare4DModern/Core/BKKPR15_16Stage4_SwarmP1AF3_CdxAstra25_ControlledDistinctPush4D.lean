import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_74_Stage1InteriorGuide4D

import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChosenSeparator4D

/-! Restrict the distinct-sheet push of CdxUltra25B 73 to a common controlled
room. Protect every nonreceiving Stage-1 surface throughout the ambient slide. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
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
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  (Sel : Extra05EPunctureSelection G)

open private core_meets_stage from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

/-- Geometry of one moved cap, indexed by the original moving puncture. -/
def CdxAstra25ControlledDistinctPush
    (x : I) (u : Sel.P x) : Prop :=
    let y := (Sel.partner x u).1
    ∃ (C' : SmoothCap4D (s2bParBdry x)) (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      (∃ N : Set M, IsOpen N ∧ HasControlDiameter r (extra05_r1WhitRadius η_fill) N ∧
        Set.range (G.C x).disc.framing ∪ Set.range (G.C y).disc.core ∪
          (S1.T y.1).stage.toThickened.thickening ⊆ N ∧
        Set.range C'.disc.framing ⊆ N ∧ ∀ w ∉ N, Φ w = w) ∧
      (∀ k, k ≠ y.1 → Disjoint (C'.disc.core '' {t : ClosedD2 | t.1 ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening) ∧
      1 < ‖u_exit‖ ∧
      (G.C y).zeroSheetPush u_exit ∈ (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt ∧
      (G.C y).zeroSheetPush u_exit ∉ Set.range (G.C y).disc.core ∧
      Φ ((G.C x).disc.core u.1) = (G.C y).zeroSheetPush u_exit ∧
      C'.disc.core u.1 = (G.C y).zeroSheetPush u_exit ∧
      C'.disc.doublePoints = (G.C x).disc.doublePoints ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
      Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} ∧
      (∀ z : I, z ≠ x → z ≠ y →
        Set.range C'.disc.core ∩ Set.range (G.C z).disc.core =
          Set.range (G.C x).disc.core ∩ Set.range (G.C z).disc.core) ∧
      ∀ m, Disjoint (Set.range C'.disc.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

/-- At a genuine meeting of distinct cap labels the full moved framing has
Whitney-scale diameter. The receiving base is the only Stage-1 surface
that can meet its open core. -/
theorem cdxAstra25_controlled_distinct_push (x : I) (u : Sel.P x)
    (hxy : x ≠ (Sel.partner x u).1)
    (hmov : HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range (G.C x).disc.framing))
    (htar : HasControlDiameter r (extra05_r1SlabClearRadius η_fill)
      (Set.range (G.C (Sel.partner x u).1).disc.core)) :
    CdxAstra25ControlledDistinctPush Sel x u := by
  unfold CdxAstra25ControlledDistinctPush
  intro y
  let v := (Sel.partner x u).2
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let C := G.C x
  let D := G.C y
  let Other := ⋃ z : {z : I // z ≠ x ∧ z ≠ y}, Set.range (G.C z.1).disc.core
  let Z := ((Kobs ∪ s2bZcore sep y) ∪ Set.range (s2bParBdry x).map) ∪ Other
  let R := ControlRadius.scale (1/2) (by norm_num) (extra05_r1WhitRadius η_fill)
  have hLip (s t : HalfLine) : |R s - R t| ≤ dist s t := by
    change |(1/2:ℝ) * _ - (1/2:ℝ) * _| ≤ _
    rw [← mul_sub,abs_mul]
    norm_num
    linarith [extra05E_r1WhitRadius_one_lipschitz η_fill s t,show 0 ≤ dist s t from dist_nonneg]
  have hfrac (t : HalfLine) : extra05_r1SlabClearRadius η_fill t ≤ (1/4 : ℝ) * R t := by
    change _ ≤ 1/4 * (1/2 * extra05_r1WhitRadius η_fill t)
    have h := chainControlRadius_le (extra05_r1WhitRadius η_fill) (N := 3) (by omega) t
    change extra05_r1SlabClearRadius η_fill t ≤ extra05_r1WhitRadius η_fill t / _ at h
    linarith [(extra05_r1WhitRadius η_fill).pos t]
  have hmeet : (Set.range C.disc.framing ∩ Set.range D.disc.core).Nonempty :=
    ⟨_,C.disc.range_core_subset ⟨u.1,rfl⟩,v,(Sel.partner_hit x u).symm⟩
  have hpair := extra05E_hasControlDiameter_union_weighted hLip
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 1/4) hfrac hfrac (by norm_num) hmov htar hmeet
  have hStage := hasControlDiameter_mono_radius (extra05E_capSep_twoRoundEta_le η_fill)
    (S1.stage1_small_capSep y.1)
  obtain ⟨c,hc,hs⟩ := core_meets_stage (G := G) y
  have hbudget := extra05E_hasControlDiameter_union_weighted (extra05E_r1WhitRadius_one_lipschitz η_fill)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/1000) (fun _ => le_rfl)
    (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill) (by norm_num) hpair hStage ⟨c,Or.inr hc,hs⟩
  obtain ⟨N,hNo,hsub,hN⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r
    (((isCompact_range C.disc.framing.continuous).union (isCompact_range D.disc.core.continuous)).union
      (S1.T y.1).stage.toThickened.isCompact_thickening) hbudget
  let U := Zᶜ ∩ N
  have hOtherCl : IsClosed Other := by
    have hLF := G.lf.subset (fun i => (G.C i).disc.range_core_subset)
    exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun z =>
      (isCompact_range (G.C z.1).disc.core.continuous).isClosed
  have hZcoreCl : IsClosed (s2bZcore sep y) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 y.1).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hZcl : IsClosed Z :=
    (((Qv.Q.S.isClosed_obstacleW.union hZcoreCl).union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union hOtherCl)
  have hUK : U ⊆ N := inter_subset_right
  have hDbase : Disjoint (Set.range D.disc.core) ((Kobs ∪ s2bZcore sep y) ∪
      Set.range (s2bParBdry x).map) :=
    ((D.disc.disjoint_K.mono_left D.disc.range_core_subset).union_right
      (G.core_disj y)).union_right (cdxUltra25B_genericCore_clear_other_attaching (G := G) x y hxy)
  have hHit : D.zeroSheetPush v.1 ∈ Set.range C.disc.core := by
    rw [D.zeroSheetPush_eq_core]
    exact ⟨u.1,Sel.partner_hit x u⟩
  have hCrossFin : {w : Euc2 | w ∈ ClosedD2 ∧ D.zeroSheetPush w ∈ Set.range C.disc.core}.Finite := by
    apply ((G.pair_fin y x (Ne.symm hxy)).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset
    rintro w ⟨hw,z,he⟩
    exact ⟨(⟨w,hw⟩,z), (D.zeroSheetPush_eq_core ⟨w,hw⟩).symm.trans he.symm,rfl⟩
  obtain ⟨R⟩ := cdxUltra25B_exists_pushDownRays Sel y
  let p : cdxUltra25B_incomingTargetSet Sel y := ⟨v,⟨x,u,rfl⟩⟩
  let a := G.r_col y / 2
  let θ := R.θ p
  have ha : 0 < a := by dsimp [a]; linarith [(G.hr_col y).1]
  have ha1 : a < 1 := by dsimp [a]; linarith [(G.hr_col y).2]
  have hθ : ‖θ‖ = 1 := R.hθ p
  let f : ℝ → Euc2 := fun t => (a+(1-a)*t) • θ
  let γ : ℝ → Euc2 := R.H ∘ f
  have hγcd : ContDiff ℝ ∞ γ := R.hH.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const)
  have hγinj : Injective γ := by
    intro s t he
    have h := R.H.injective he
    have hnθ : θ ≠ 0 := by intro hh; rw [hh,norm_zero] at hθ; norm_num at hθ
    have h' := smul_left_injective ℝ hnθ h
    change a+(1-a)*s = a+(1-a)*t at h'
    exact mul_left_cancel₀ (sub_ne_zero.mpr ha1.ne') (add_left_cancel h')
  have hγimm (t : ℝ) : deriv γ t ≠ 0 := by
    intro hz
    have hd : HasDerivAt f ((1-a) • θ) t := by
      simpa [f] using (((hasDerivAt_id t).const_mul (1-a)).const_add a).smul_const θ
    have h := ((R.hHinv.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t
      ((hγcd.differentiable (by simp) t).hasDerivAt)
    have he : ((R.H.symm : Euc2 → Euc2) ∘ γ) = f := by
      funext s; exact R.H.symm_apply_apply (f s)
    rw [he] at h
    have heq := h.unique hd
    rw [hz,map_zero] at heq
    have hnθ : θ ≠ 0 := by intro hh; rw [hh,norm_zero] at hθ; norm_num at hθ
    exact smul_ne_zero (sub_ne_zero.mpr ha1.ne') hnθ heq.symm
  have hγ0 : γ 0 = v.1 := by
    change R.H ((a+(1-a)*0) • θ) = v.1
    rw [mul_zero,add_zero]
    exact R.hStart p
  let s (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Icc a 1 :=
    ⟨a+(1-a)*t,⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) ht.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr ht.2)]⟩⟩
  have hγParam (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      γ t = (R.param p (s t ht) : Euc2) := rfl
  have hγClosed (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ClosedD2 := by
    rw [hγParam t ht]
    exact (R.param p (s t ht)).2
  have hUnique (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ht0 : 0 < t)
      (z : I) (w : ClosedD2)
      (he : D.zeroSheetPush (γ t) = (G.C z).disc.core w) :
      (z,w) = (y,R.param p (s t ht)) := by
    have hs : G.r_col y / 2 < (s t ht).1 := by
      change a < a+(1-a)*t
      nlinarith [mul_pos (sub_pos.mpr ha1) ht0]
    have he' : D.zeroSheetPush (R.param p (s t ht)).1 = (G.C z).disc.core w := by
      rw [← hγParam t ht]
      exact he
    exact R.core_unique_after_start p (s t ht) hs z w
      ((D.zeroSheetPush_eq_core (R.param p (s t ht))).symm.trans he')
  have hArcUnique (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Euc2) (hw : w ∈ ClosedD2)
      (he : D.zeroSheetPush (γ t) = D.zeroSheetPush w) : w = γ t := by
    by_cases ht0 : t = 0
    · rw [ht0,hγ0,D.zeroSheetPush_eq_core v,D.zeroSheetPush_eq_core (⟨w,hw⟩ : ClosedD2)] at he
      rcases Sel.partner_unique x u y ⟨w,hw⟩ he with h | h
      · exact (hxy (congrArg Prod.fst h).symm).elim
      · rw [ht0,hγ0]
        exact congrArg (fun p : I × ClosedD2 => p.2.1) h
    · rw [D.zeroSheetPush_eq_core (⟨w,hw⟩ : ClosedD2)] at he
      exact (congrArg (fun p : I × ClosedD2 => p.2.1)
        (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) y ⟨w,hw⟩ he)).trans (hγParam t ht).symm
  have hArcRoom (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : D.zeroSheetPush (γ t) ∈ U := by
    have hc : D.zeroSheetPush (γ t) ∈ Set.range D.disc.core :=
      ⟨⟨γ t,hγClosed t ht⟩,(D.zeroSheetPush_eq_core ⟨γ t,hγClosed t ht⟩).symm⟩
    refine ⟨?_,hsub (Or.inl (Or.inr hc))⟩
    rintro (h | h)
    · exact disjoint_left.mp hDbase hc h
    · obtain ⟨z,w,he⟩ := mem_iUnion.mp h
      by_cases ht0 : t = 0
      · rw [ht0,hγ0,D.zeroSheetPush_eq_core v] at he
        rcases Sel.partner_unique x u z.1 w he.symm with h | h
        · exact z.2.1 (congrArg Prod.fst h)
        · exact z.2.2 (congrArg Prod.fst h)
      · exact z.2.2 (congrArg Prod.fst (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) z.1 w he.symm))
  have hArcNoCross (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      D.zeroSheetPush (γ t) ∉ Set.range C.disc.core := by
    rintro ⟨w,he⟩
    exact hxy (congrArg Prod.fst (hUnique t ⟨ht.1.le,ht.2⟩ ht.1 x w he.symm))
  obtain ⟨δ,hδ,hRad⟩ := cdxUltra25B_actual_target_radial_entry_interior (G := G) y θ hθ
  have hExit (t : ℝ) (ht : t ∈ Ioc (1:ℝ) (1+δ/2)) :
      1 < ‖γ t‖ ∧ D.zeroSheetPush (γ t) ∈ (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt := by
    let e := (1-a)*(t-1)
    have he0 : 0 < e := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr ht.1)
    have heδ : e < δ := by
      dsimp [e]; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ht.1.le),ht.2]
    have hef : f t = (1+e) • θ := by dsimp [f,e]; congr 1; ring
    have hn : ‖f t‖ = 1+e := by rw [hef,norm_smul,Real.norm_of_nonneg (by linarith),hθ,mul_one]
    have hγf : γ t = f t := R.hExterior (f t) (by rw [hn]; linarith)
    rw [hγf,hn,hef]
    exact ⟨by linarith,hRad e he0 heδ⟩
  obtain ⟨Φ,ue,heOut,heStage,_,heT,hΦout,hΦZ,hΦN,hMove,hInt⟩ :=
    cdxUltra25B_pushDown_core_along_given_arc D (Set.range C.disc.core) U Z N
      ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt) (isCompact_range C.disc.core.continuous).isClosed
      (hZcl.isOpen_compl.inter hNo) hUK (disjoint_compl_left.mono_left inter_subset_left) v.1
      ((Sel.partner_lt_rcol x u).trans (G.hr_col y).2) hHit hCrossFin
      γ hγcd hγinj hγimm hγ0 hγClosed hArcUnique hArcRoom hArcNoCross (δ/2) (by positivity) hExit
  have hFixK : ∀ z ∈ Kobs, Φ z = z := fun z hz => hΦZ z (Or.inl (Or.inl (Or.inl hz)))
  have hImgK : Disjoint (Φ '' Set.range C.disc.framing) Kobs := by
    rw [Set.disjoint_left]
    rintro z ⟨w,hw,he⟩ hz
    have hh := Φ.injective (he.trans (hFixK z hz).symm)
    exact disjoint_left.mp C.disc.disjoint_K (hh ▸ hw) hz
  have hfix : ∀ p : attachingRegion, Φ ((s2bParBdry x).map p) = (s2bParBdry x).map p :=
    fun p => hΦZ _ (Or.inl (Or.inr ⟨p,rfl⟩))
  let C' := C.mapDiffeoRel Φ hImgK hfix
  have hCo : Set.range C'.disc.core = Φ '' Set.range C.disc.core :=
    (C.mapDiffeoRel_image_eq Φ hImgK hfix).2
  have hMove' : Φ (C.disc.core u.1) = D.zeroSheetPush ue := by
    rw [Sel.partner_hit x u,← D.zeroSheetPush_eq_core v]
    exact hMove
  have hInt' : Set.range C'.disc.core ∩ Set.range D.disc.core =
      (Set.range C.disc.core ∩ Set.range D.disc.core) \ {C.disc.core u.1} := by
    rw [hCo,hInt,D.zeroSheetPush_eq_core,Sel.partner_hit x u]
  have hsize : Set.range C'.disc.framing ⊆ N := by
    rw [(C.mapDiffeoRel_image_eq Φ hImgK hfix).1]
    exact image_subset_iff.mpr fun z hz => hΦN (hsub (Or.inl (Or.inl hz)))
  have hstage (k : Qv.Q.S.κ) (hk : k ≠ y.1) :
      Disjoint (C'.disc.core '' {t : ClosedD2 | t.1 ∈ OpenD2}) (S1.T k).stage.toThickened.thickening := by
    rw [disjoint_left]
    rintro z ⟨t,ht,rfl⟩ hz
    have hFixStage (w : M) (hw : w ∈ (S1.T k).stage.toThickened.thickening) : Φ w = w :=
      hΦZ w (Or.inl (Or.inl (Or.inr (Or.inl
        (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hk.symm hw)))))
    change Φ (C.disc.core t) ∈ (S1.T k).stage.toThickened.thickening at hz
    have he := Φ.injective (hFixStage _ hz)
    exact G.open_disj x t ht (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,he ▸ hz⟩)))
  refine ⟨C',Φ,ue,⟨N,hNo,hN,hsub,hsize,fun w hw => hΦout w (fun h => hw (hUK h))⟩,hstage,heOut,heStage,heT,hMove',hMove',C.mapDiffeoRel_doublePoints_eq_v5 Φ hImgK hfix,
    fun p => (C'.disc.agrees_boundary p).trans (C.disc.agrees_boundary p).symm,hInt',?_,?_⟩
  · intro z hzx hzy
    have hFix (m : M) (hm : m ∈ Set.range (G.C z).disc.core) : Φ m = m :=
      hΦZ m (Or.inr (mem_iUnion.mpr ⟨⟨z,hzx,hzy⟩,hm⟩))
    rw [hCo]
    ext m; constructor
    · rintro ⟨⟨w,hw,he⟩,hm⟩
      have h := Φ.injective (he.trans (hFix m hm).symm)
      exact ⟨h ▸ hw,hm⟩
    · rintro ⟨hm,hz⟩
      exact ⟨⟨m,hm,hFix m hz⟩,hz⟩
  · intro m
    have hFix (z : M) (hz : z ∈ Set.range (sep.M_A1 m).disc.core ∪
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) : Φ z = z :=
      hΦZ z (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m,hz⟩)))))
    rw [hCo,Set.disjoint_left]
    rintro z ⟨w,hw,he⟩ hz
    have h := Φ.injective (he.trans (hFix z hz).symm)
    exact disjoint_left.mp (cdxUltra25B_prop162_mustSeparate_empty (G := G) x m)
      (h ▸ hw) hz

/-- Select an actual Step F separator admitting controlled one-hit transfers at
every distinct-label puncture of its generic family. -/
theorem cdxAstra25_choose_separator_with_distinct_push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D)
    (hMB_clear : ∀ k l (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range (E2.M_1 (k, true)).disc.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D)) :
    ∃ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)) (Sel : Extra05EPunctureSelection G),
      (∀ k, sep.M_A1 k = E2.M_1 (k,false) ∧ sep.M_B1 k = E2.M_1 (k,true)) ∧
      sep.Z_fill_sep = E2.Z_fill_sep ∧
      ∀ x (u : Sel.P x), x ≠ (Sel.partner x u).1 → CdxAstra25ControlledDistinctPush Sel x u := by
  obtain ⟨sep,hbase,hfill,hsize,G,⟨Sel⟩,_⟩ :=
    cdxAstra25_choose_stepF_separator_with_control Qv hLift hFull outCaps S1 hClear_car
      C0 B hKpar_cl D E2 hMB_clear
  refine ⟨sep,G,Sel,hbase,hfill,?_⟩
  intro x u hxy
  exact cdxAstra25_controlled_distinct_push Sel x u hxy ((hsize x).mono (G.sub x))
    ((hsize _).mono ((G.C _).disc.range_core_subset.trans (G.sub _)))

#print axioms cdxAstra25_controlled_distinct_push
#print axioms cdxAstra25_choose_separator_with_distinct_push
end Poincare4DModern.Core
