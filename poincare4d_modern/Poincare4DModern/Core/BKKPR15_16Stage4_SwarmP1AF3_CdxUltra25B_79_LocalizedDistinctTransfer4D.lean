import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_74_Stage1InteriorGuide4D

/-! Transfer a selected distinct-sheet hit using arbitrarily small source-domain support
on the moving core. The unchanged retained image is protected throughout the ambient move;
only the designated source patch can acquire a new Stage-1 intersection. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section Transfer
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

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

/-- A real selected crossing between distinct sheets, including a B/B
hit, is moved into the actual thickening of the partner's Stage-1
surface. No new hit with a third parallel core is introduced, the old
moving boundary and main-cap core clearance survive, and the exact
selected crossing is deleted from the intersection with the target.

The resulting cap is not yet a legal branch, because its new marked
point is now on Stage 1. It needs the fresh transverse-body tubing. -/
theorem cdxUltra25B_transfer_actual_distinct_hit_localized
    (x : I) (u : Sel.P x) (hxy : x ≠ (Sel.partner x u).1)
    (d : ℝ) (hd : 0 < d) :
    let y := (Sel.partner x u).1
    ∃ (C' : SmoothCap4D (s2bParBdry x)) (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      1 < ‖u_exit‖ ∧
      (G.C y).zeroSheetPush u_exit ∈ (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt ∧
      (G.C y).zeroSheetPush u_exit ∉ Set.range (G.C y).disc.core ∧
      Φ ((G.C x).disc.core u.1) = (G.C y).zeroSheetPush u_exit ∧
      C'.disc.core u.1 = (G.C y).zeroSheetPush u_exit ∧
      (∀ w : ClosedD2, C'.disc.core w = Φ ((G.C x).disc.core w)) ∧
      (∀ w : ClosedD2, d ≤ ‖w.1-u.1.1‖ →
        Φ ((G.C x).disc.core w) = (G.C x).disc.core w ∧
        C'.disc.core w = (G.C x).disc.core w) ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
      Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} ∧
      (∀ z : I, z ≠ x → z ≠ y →
        Set.range C'.disc.core ∩ Set.range (G.C z).disc.core =
          Set.range (G.C x).disc.core ∩ Set.range (G.C z).disc.core) ∧
      ∀ m, Disjoint (Set.range C'.disc.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  intro y
  let v := (Sel.partner x u).2
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let C := G.C x
  let D := G.C y
  let Other := ⋃ z : {z : I // z ≠ x ∧ z ≠ y}, Set.range (G.C z.1).disc.core
  let Ret := C.disc.core '' {w : ClosedD2 | d ≤ ‖w.1-u.1.1‖}
  let Z0 := ((Kobs ∪ s2bZcore sep y) ∪ Set.range (s2bParBdry x).map) ∪ Other
  let Z := Z0 ∪ Ret
  let U := Zᶜ
  let N := Kobsᶜ
  have hOtherCl : IsClosed Other := by
    have hLF := G.lf.subset (fun i => (G.C i).disc.range_core_subset)
    exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun z =>
      (isCompact_range (G.C z.1).disc.core.continuous).isClosed
  have hZcoreCl : IsClosed (s2bZcore sep y) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 y.1).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hRetCl : IsClosed Ret :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image C.disc.core.continuous).isClosed
  have hZcl : IsClosed Z :=
    ((((Qv.Q.S.isClosed_obstacleW.union hZcoreCl).union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union hOtherCl).union hRetCl)
  have hUK : U ⊆ N := fun m hm hK => hm (Or.inl (Or.inl (Or.inl (Or.inl hK))))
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
    rintro ((h | h) | h)
    · exact disjoint_left.mp hDbase hc h
    · obtain ⟨z,w,he⟩ := mem_iUnion.mp h
      by_cases ht0 : t = 0
      · rw [ht0,hγ0,D.zeroSheetPush_eq_core v] at he
        rcases Sel.partner_unique x u z.1 w he.symm with h | h
        · exact z.2.1 (congrArg Prod.fst h)
        · exact z.2.2 (congrArg Prod.fst h)
      · exact z.2.2 (congrArg Prod.fst (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) z.1 w he.symm))
    · obtain ⟨w,hw,he⟩ := h
      by_cases ht0 : t = 0
      · rw [ht0,hγ0,D.zeroSheetPush_eq_core v] at he
        rcases Sel.partner_unique x u x w he.symm with he' | he'
        · have hw' : d ≤ ‖w.1-u.1.1‖ := hw
          rw [congrArg (fun q : I × ClosedD2 => q.2.1) he',sub_self,norm_zero] at hw'
          exact (not_le_of_gt hd) hw'
        · exact hxy (congrArg Prod.fst he')
      · exact hxy (congrArg Prod.fst (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) x w he.symm))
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
  obtain ⟨Φ,ue,heOut,heStage,_,heT,_,hΦZall,_,hMove,hInt⟩ :=
    cdxUltra25B_pushDown_core_along_given_arc D (Set.range C.disc.core) U Z N
      ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt) (isCompact_range C.disc.core.continuous).isClosed
      hZcl.isOpen_compl hUK disjoint_compl_left v.1
      ((Sel.partner_lt_rcol x u).trans (G.hr_col y).2) hHit hCrossFin
      γ hγcd hγinj hγimm hγ0 hγClosed hArcUnique hArcRoom hArcNoCross (δ/2) (by positivity) hExit
  have hΦZ (m : M) (hm : m ∈ Z0) : Φ m = m := hΦZall m (Or.inl hm)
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
  refine ⟨C',Φ,ue,heOut,heStage,heT,hMove',?_,
    (fun _ => rfl),?_,
    fun p => (C'.disc.agrees_boundary p).trans (C.disc.agrees_boundary p).symm,hInt',?_,?_⟩
  · exact hMove'
  · intro w hw
    have h := hΦZall (C.disc.core w) (Or.inr ⟨w,hw,rfl⟩)
    exact ⟨h,h⟩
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

end Transfer
#print axioms cdxUltra25B_transfer_actual_distinct_hit_localized
end Poincare4DModern.Core
