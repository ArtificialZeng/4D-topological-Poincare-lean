import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_95_AProtectedBudgetedEndpoints4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D

/-! Regular continuation of a sphere-side meridian across the selected native seam. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- For an actual handle on this body, the entire full frame of the punctured
sphere continues to a seam-centered circle in the overlapping base and torus charts.
The second annulus avoids the fixed seam obstacles and the own retained base. -/
theorem cdxAstra25_actual_sphere_to_torus_seam
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1)
      (A J : Cdx25B2RegularAnnulus M) (r₁ ν : ℝ),
      let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      let a := (S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1
      1 < r₁ ∧ 0 < ν ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        J.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, J.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a+ν • q.1.2.1,r₁ • q.1.1.1))) ∧
      (∀ w ∈ J.F '' cdx25B_annulus, ∃ v : Euc4,
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false v) = w) ∧
      Disjoint (A.F '' cdx25B_openAnnulus) (J.F '' cdx25B_annulus) ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
      Disjoint (J.F '' cdx25B_annulus)
        (cdx25B2_seamFixedObs B t.1 Sph ∪ S1.B.swarmRetainedBase S1.ρ t.1) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (J.F '' cdx25B_annulus) := by
  intro t
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1
  let F := (S1.B.base t.1).F (S1.ρ t.1)
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body cdx25B2_dualSpherePieceV2 B hFull probe hClear t.1
  obtain ⟨U,hU,hUsub,hUcd,hUbij,hUinj⟩ := cdx25B_native_chart_of_sphere Sph
  have hRet : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph.hε_pos])))).trans hUsub
  have hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T t.1).stage.toThickened.thickening :=
    fun a ha b hb => (S1.stage1_small_capSep t.1 a ha b hb).trans_le
      ((stage4CapSepRadius_le_target_A3 _ _).trans (stage4TargetRadius_lt_etaFill_A3 _ _).le)
  obtain ⟨Room,hRoom,hRoomSub,hRoomSmall⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r
    (S1.T t.1).stage.toThickened.isCompact_thickening hSmall
  obtain ⟨dbox,hdbox,hBoxSub,hBoxRoom,hBoxClear⟩ :=
    cdx25B2_native_seam_clear_box B t.1 Sph hFull probe hClear t.2.1 z hU hRet hUcd hRoom hRoomSub
  obtain ⟨Wtr,Ttr,hW,hWsub,hTcd,hTbij,hTinj,hCompat,hSeam,hJac⟩ :=
    cdx25B_common_native_seam_chart t.1 t.2.1 false hU hRet
  have hTW : IsOpen (Ttr '' Wtr) := isOpen_image_of_contMDiffOn_bijective_fderiv
    hW hTcd.contMDiffOn (fun w hw => by simpa using hTbij w hw) hW Subset.rfl
  obtain ⟨e,he,heBox⟩ := cdx25B2_prod_box_subset_open a hTW (by
    rintro _ ⟨⟨u,v⟩,⟨rfl,hv⟩,rfl⟩
    exact ⟨_,hWsub ⟨(_,v),⟨rfl,hv⟩,rfl⟩,hSeam v (mem_closedBall_zero_iff.mp hv)⟩)
  let d := min dbox e
  have hd : 0 < d := lt_min hdbox he
  have hdB : d ≤ dbox := min_le_left _ _
  have hde : d ≤ e := min_le_right _ _
  obtain ⟨Sph',b,δ,R,src,A,hs,hsd,hRb,hPos,_,hRange,_,hAbove,_,_,_,hδ,hR,_,hIn,hOut,
      hCar,hEx,hSp,hAS⟩ :=
    cdx25B_wide_budgeted_native_radial_exit B hFull probe hClear x j Sph z
      (show 0 < d/4 by positivity) (fun _ => d) (fun _ _ => hd)
      (c := 1/8) (by norm_num) hRoom hRoomSub hRoomSmall hU hUsub hUcd hUbij
  have hab : dist ((S1.C t.1).u t.2.1+((S1.δ t.1).1 t.2.1+src) • z.1) a = src := by
    rw [dist_eq_norm,add_smul]
    have he : (S1.C t.1).u t.2.1+((S1.δ t.1).1 t.2.1 • z.1+src • z.1)-a = src • z.1 := by dsimp [a]; abel
    rw [he,norm_smul,Real.norm_of_nonneg hs.le,norm_eq_one_of_boundaryS1 z,mul_one]
  let c := (S1.C t.1).u t.2.1+((S1.δ t.1).1 t.2.1+src) • z.1
  change dist b c < 1/8*src at hPos
  change dist c a = src at hab
  have hba : dist b a < d/2 := calc
    _ ≤ dist b c + dist c a := dist_triangle _ _ _
    _ < d/2 := by rw [hab]; linarith only [hsd,hd,hPos]
  obtain ⟨δ',A',hδ',_,hd',hcl,hop,hain,haout,_⟩ :=
    cdx25B_full_base_exit_face_in_ball A F b b hδ (show 0 < d/2 by positivity)
      (by rw [dist_self]; positivity) hOut
  have hRbd : R ≤ 1+d := hRb.le
  let r₁ := (1+R)/2
  have hr₁ : 1 < r₁ := by dsimp [r₁]; linarith
  have hrR : r₁ < R := by dsimp [r₁]; linarith
  let ν := d/4
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hId : tgReflY2D true = ContinuousLinearMap.id ℝ Euc2 := by
    ext v i; fin_cases i <;> simp [tgReflY2D]
  have hδquarter : δ' ≤ d/4 := by linarith only [hd']
  obtain ⟨N,Φ,hN,hsub,hcd,hbij,hinj,hΦin,hΦout,hΦrange⟩ :=
    s31c_seam_stageA_adapter4D (a_exit := b) (a_tgt := a) hδ' hν hr₁ hrR
      (isOpen_ball (x := a) (ε := d)) (convex_ball a d)
      (fun y hy => mem_ball.mpr (by linarith only [mem_closedBall.mp hy,dist_triangle y b a,hδquarter,hba,hd]))
      (M_tgt := ContinuousLinearMap.id ℝ Euc2) (fun w hw => by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hν.le,
          ContinuousLinearMap.id_apply]
        exact (mul_le_of_le_one_right hν.le hw).trans_lt (by dsimp [ν]; linarith only [hd]))
      true (by rw [hId,ContinuousLinearMap.comp_id]; change 0 < LinearMap.det LinearMap.id; simp)
  have hΦloc (w) (hw : w ∈ cdx25B_annulus) : Φ w ∈ childBAnnProdBox a d (1+d) ∧
      1 < ‖(euc4ToEuc2Prod (Φ w)).2‖ ∧ ‖(euc4ToEuc2Prod (Φ w)).2‖ ≤ R := by
    have hh := hΦrange w hw
    exact ⟨⟨euc4ToEuc2Prod (Φ w), ⟨ball_subset_closedBall hh.1,
      mem_closedBall_zero_iff.mpr (hh.2.2.1.trans hRbd)⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩,
      hr₁.trans_le hh.2.1,hh.2.2.1⟩
  have subBox {f : ℝ} (hf : d ≤ f) : childBAnnProdBox a d (1+d) ⊆ childBAnnProdBox a f (1+f) :=
    Set.image_mono (Set.prod_mono (closedBall_subset_closedBall hf) (closedBall_subset_closedBall (by linarith)))
  obtain ⟨J,hJ,hsep,_⟩ := cdx25B_lift_native_radial_bridge hU hUcd hUbij hUinj A' (hop.trans hAbove)
    hN hsub hcd hbij hinj (by rintro _ ⟨w,hw,rfl⟩; exact ⟨hBoxSub (subBox hdB (hΦloc w hw).1),(hΦloc w hw).2.2⟩)
  have hjSub : J.F '' cdx25B_annulus ⊆ F '' childBAnnProdBox a dbox (1+dbox) := by
    rintro _ ⟨w,hw,rfl⟩; exact ⟨Φ w,subBox hdB (hΦloc w hw).1,congrFun hJ.symm w⟩
  have hfixed : cdx25B2_seamFixedObs B t.1 Sph' ⊆ cdx25B2_seamFixedObs B t.1 Sph :=
    union_subset_union Subset.rfl hRange
  refine ⟨Sph',A',J,r₁,ν,hr₁,hν,fun q => (hain q).trans (hIn q),?_,?_,?_,hsep,
    hCar.mono_left hcl,hEx.mono_left hcl,hSp.mono_left hcl,hAS.mono hcl,
    (hBoxClear.mono hjSub hfixed).union_right ?_,hRoomSmall.mono (hjSub.trans hBoxRoom)⟩
  · intro q
    rw [hJ,Function.comp_apply,hΦin,haout,hId,ContinuousLinearMap.id_apply]
  · intro q
    rw [hJ,Function.comp_apply,hΦout,ContinuousLinearMap.id_apply]
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv,ht⟩ := heBox (subBox hde (hΦloc w hw).1)
    refine ⟨v,?_⟩
    rw [hJ,Function.comp_apply,← ht]
    exact (hCompat v hv).2.symm
  · apply disjoint_left.mpr
    rintro _ ⟨w,hw,rfl⟩ ⟨_,⟨v,hv,rfl⟩,heq⟩
    have h_v : handleToEuc4 v ∈ U := hRet ⟨(v.1.1,v.2.1),⟨⟨norm_le_one_of_closedD2 v.1,hv⟩,v.2.2⟩,rfl⟩
    rw [hJ,Function.comp_apply] at heq
    have hpar := hUinj h_v (hBoxSub (subBox hdB (hΦloc w hw).1)) heq
    have hgt := (hΦloc w hw).2.1
    rw [← hpar,euc4ToEuc2Prod_handleToEuc4] at hgt
    exact (not_lt_of_ge (norm_le_one_of_closedD2 v.2)) hgt

/-- With the selected body and its longitude caps fixed before the index, shorten
the literal meridian departure so its entire frame misses both incoming pieces. -/
theorem cdxAstra25_same_body_protected_meridian_seam
    (D : CdxUltra25SelectedWideBodyData Sel) (CA : Extra05ESub25ChildAData D.Body)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (i : Cdx25p1SelectedBodyPuncIdx D) :
    let t := cdx25p1_selectedPartnerTorus D i
    let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) t.1)
      (A J : Cdx25B2RegularAnnulus M) (r₁ ν d : ℝ),
      1 < r₁ ∧ 0 < ν ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        J.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, J.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a+ν • q.1.2.1,r₁ • q.1.1.1))) ∧
      (∀ w ∈ J.F '' cdx25B_annulus, ∃ v : Euc4,
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false v) = w) ∧
      Disjoint (A.F '' cdx25B_openAnnulus) (J.F '' cdx25B_annulus) ∧
      Disjoint (J.F '' cdx25B_annulus) (cdx25B2_seamFixedObs D.B t.1 Sph ∪
        S1.B.swarmRetainedBase S1.ρ t.1) ∧
      Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) Sph d ∧
      Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
        (cdx25p1_actualChildAFullUnion D CA ∪ A.F '' cdx25B_annulus ∪ J.F '' cdx25B_annulus) := by
  intro t z a
  obtain ⟨Sph,A,J,r₁,ν,hr,hν,hIn,hMatch,hOut,hTorus,hSep,hCar,_,_,_,hJ,_⟩ :=
    cdxAstra25_actual_sphere_to_torus_seam D.B hFull probe hClear i.1 (D.f i.1 i.2)
  let seam := cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2)
  let Z := cdx25p1_actualChildAFullUnion D CA ∪ A.F '' cdx25B_annulus ∪ J.F '' cdx25B_annulus
  obtain ⟨hZA,hCA⟩ := cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA
  have hZA' : IsClosed Z :=
    (hZA.union (cdx25B_regular_annulus_compact A).isClosed).union (cdx25B_regular_annulus_compact J).isClosed
  have hsA : Disjoint seam (A.F '' cdx25B_annulus) := by
    dsimp only [seam]
    rw [cdx25p1_meridianSeam_eq_literal_bB,(D.hSelected i.1 i.2).2.1]
    exact hCar.symm.mono_left (cdx25B_wide_seam_in_body D.B i.1 (D.f i.1 i.2))
  have hsBody : seam ⊆ ⋃ y, (D.B.branch y).bodyEnv := by
    have hb := cdx25p1_meridianSeam_subset_body D i
    rw [D.hEnv] at hb
    exact fun w hw => mem_iUnion.mpr ⟨i.1,hb hw⟩
  have hsFixed : seam ⊆ cdx25B2_seamFixedObs D.B t.1 Sph := by
    intro w hw
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hsBody hw)))))))
  have hsJ : Disjoint seam (J.F '' cdx25B_annulus) := hJ.symm.mono_left (hsFixed.trans subset_union_left)
  have hsZ : seam ⊆ Zᶜ := fun _ hw => disjoint_left.mp (((hCA i).union_right hsA).union_right hsJ) hw
  obtain ⟨d,_,hReady,hExit⟩ := cdx25p1_sphereReady_exit_in_room D i Sph Zᶜ hZA'.isOpen_compl hsZ (b := 1) one_pos
  exact ⟨Sph,A,J,r₁,ν,d,hr,hν,hIn,hMatch,hOut,hTorus,hSep,hJ,hReady,
    disjoint_left.mpr (fun _ hw => hExit hw)⟩

#print axioms cdxAstra25_actual_sphere_to_torus_seam
#print axioms cdxAstra25_same_body_protected_meridian_seam
end Poincare4DModern.Core
