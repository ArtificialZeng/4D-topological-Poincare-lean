import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianHandle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_63_PositiveSelectedBothEntries4D

/-! The full longitude filling preserves an outer subannulus of the selected
straight entry. Its image lies in the interior parameters of the opposite cap. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private not_locally_injective_on_collapsed_fibre from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianHandle4D

private lemma fst_handle (p : StandardHandle) :
    euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  congrArg Prod.fst (euc4ToEuc2Prod_handleToEuc4 p)

private lemma snd_handle (p : StandardHandle) :
    euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  congrArg Prod.snd (euc4ToEuc2Prod_handleToEuc4 p)

/-- Complete a straight longitude entry by scaling in the opposite cap's
product coordinates. The entire outer band from radius 59/64 is unchanged. -/
theorem cdxAstra25_straight_entry_continuous_completion
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {Q : Euc4 → Euc4} {U : Set Euc4} (hQ : ContinuousOn Q U)
    (hband : ∀ p : StandardHandle, 29/32 ≤ ‖p.1.1‖ → handleToEuc4 p ∈ U)
    (hQin : ∀ p : StandardHandle, 29/32 ≤ ‖p.1.1‖ →
      ‖euc4FstCLM (Q (handleToEuc4 p))‖ < 1 ∧ ‖euc4SndCLM (Q (handleToEuc4 p))‖ < 1) :
    ∃ A : C(StandardHandle,M), range A ⊆ C.disc.framing '' handleInterior ∧
      (∀ p : StandardHandle, 59/64 ≤ ‖p.1.1‖ → A p = C.disc.extMap (Q (handleToEuc4 p))) ∧
      ∀ p : StandardHandle, ‖p.1.1‖ ≤ 117/128 → A p = C.disc.extMap 0 := by
  let k (p : StandardHandle) := 1 - r2b_09b_betaStr ‖p.1.1‖
  let H (p : StandardHandle) := k p • Q (handleToEuc4 p)
  have hr : Continuous (fun p : StandardHandle => ‖p.1.1‖) :=
    (continuous_subtype_val.comp continuous_fst).norm
  have hk : Continuous k := continuous_const.sub (contDiff_r2b_09b_betaStr.continuous.comp hr)
  have hinner (p : StandardHandle) (h : ‖p.1.1‖ ≤ 117/128) : H p = 0 := by
    simp [H,k,r2b_09b_betaStr_one h]
  have houter (p : StandardHandle) (h : 59/64 ≤ ‖p.1.1‖) : H p = Q (handleToEuc4 p) := by
    simp [H,k,r2b_09b_betaStr_zero h]
  let I := {p : StandardHandle | ‖p.1.1‖ ≤ 117/128}
  let O := {p : StandardHandle | 29/32 ≤ ‖p.1.1‖}
  have hcI : ContinuousOn H I := continuousOn_const.congr (fun p hp => hinner p hp)
  have hcO : ContinuousOn H O :=
    hk.continuousOn.smul (hQ.comp isEmbedding_handleToEuc4.continuous.continuousOn hband)
  have hcov : I ∪ O = univ := eq_univ_iff_forall.mpr fun p => by
    change ‖p.1.1‖ ≤ 117/128 ∨ 29/32 ≤ ‖p.1.1‖
    rcases le_total ‖p.1.1‖ (117/128) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hH : Continuous H := continuousOn_univ.mp (hcov ▸ hcI.union_of_isClosed hcO
    (isClosed_le hr continuous_const) (isClosed_le continuous_const hr))
  let A : C(StandardHandle,M) := ⟨C.disc.extMap ∘ H,C.disc.contMDiff_extMap.continuous.comp hH⟩
  refine ⟨A,?_,fun p hp => congrArg C.disc.extMap (houter p hp),
    fun p hp => congrArg C.disc.extMap (hinner p hp)⟩
  rintro _ ⟨p,rfl⟩
  have hIn : ‖euc4FstCLM (H p)‖ < 1 ∧ ‖euc4SndCLM (H p)‖ < 1 := by
    by_cases h : ‖p.1.1‖ ≤ 117/128
    · simp [hinner p h]
    · have hq := hQin p (by linarith)
      have hk0 : 0 ≤ k p := sub_nonneg.mpr (r2b_09b_betaStr_bounds _).2
      have hk1 : k p ≤ 1 := sub_le_self _ (r2b_09b_betaStr_bounds _).1
      simp only [H,map_smul,norm_smul,Real.norm_of_nonneg hk0]
      exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hk1).trans_lt hq.1,
        (mul_le_of_le_one_left (norm_nonneg _) hk1).trans_lt hq.2⟩
  let q : StandardHandle := (⟨_,mem_closedBall_zero_iff.mpr hIn.1.le⟩,
    ⟨_,mem_closedBall_zero_iff.mpr hIn.2.le⟩)
  refine ⟨q,⟨mem_ball_zero_iff.mpr hIn.1,mem_ball_zero_iff.mpr hIn.2⟩,?_⟩
  change C.disc.framing q = C.disc.extMap (H p)
  rw [← C.disc.extMap_eq,show handleToEuc4 q = H p from euc2ProdToEuc4_euc4ToEuc2Prod _]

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

private theorem actual_longitude_fill
    {ρ : Qv.Q.S.κ → ℝ} {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {W : CdxUltra25WideGlobalPlan Sel V ρ} {GN : CdxUltra25WideGluedNeckAndOuterData W}
    (B : CdxUltra25WideBodyData GN) (p : S2BPuncIdx Sel) (j : Fin (B.branch p.1).g)
    {lo : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ} :
    let q : S2BPuncIdx Sel := ⟨p.1,(B.branch p.1).puncEquiv j⟩
    let y := (Sel.partner q.1 q.2).1
    let tr := cdxAstra25_oppositeTransition (G := G) V y
    let τ := W.old.τ_star q
    let φ := W.old.φ_star q
    let s := W.old.s_star q
    let e := W.old.ε_s q
    let u := W.old.ε_t0 q
    let v := W.old.ε_t1 q
    let sign := (GN.glued q).sgnV1
    ∀ E : R2BChildAEntryBundle (isB := y.2.1.isRight) tr τ φ s e u v sign
        (lo y) ((1 + lo y) / 2) 1,
      let C := G.C (s2bOppBranch y)
      let Q := r2b_09b_straightEntryMap tr τ φ s e u v sign E.c_Lam
      let f := C.disc.extMap ∘ Q
      (∀ t : attachingRegion, f (handleToEuc4 t.1) = ((B.branch p.1).bA j).map t) →
      ∃ A : C(StandardHandle,M), range A ⊆ C.disc.framing '' handleInterior ∧
        (∀ t : attachingRegion, A t.1 = ((B.branch p.1).bA j).map t) ∧
        (∀ t : StandardHandle, 59/64 ≤ ‖t.1.1‖ → A t = f (handleToEuc4 t)) ∧
        (∀ t : StandardHandle, ‖t.1.1‖ ≤ 117/128 → A t = C.disc.extMap 0) ∧
        HasControlDiameter r (extra05_r1WhitRadius η_fill) (range A) ∧
        Disjoint (range A) (stage3WhitneyObstacle P Qv.Q.S.F') := by
  intro q y tr τ φ s e u v sign E C Q f hb
  obtain ⟨A,hA,hAE,hconst⟩ := cdxAstra25_straight_entry_continuous_completion C E.hQ_cd.continuousOn
    (fun t ht => E.hKent_UQ (by simp only [mem_ofPred_eq,fst_handle,snd_handle]; exact ⟨ht,norm_le_one_of_closedD2 _,norm_le_one_of_closedD2 _⟩))
    (fun t ht => by
      have hb := E.hQ_bounds (handleToEuc4 t) (by rwa [fst_handle])
        (by rw [fst_handle]; exact norm_le_one_of_closedD2 _)
        (by rw [snd_handle]; exact norm_le_one_of_closedD2 _)
      exact ⟨hb.2.1,hb.2.2.1.trans (by norm_num)⟩)
  have hsub := hA.trans (image_subset_range _ _)
  refine ⟨A,hA,?_,hAE,hconst,(cdx25B_generic_small G (s2bOppBranch y)).mono hsub,
    C.disc.disjoint_K.mono_left hsub⟩
  intro t
  exact (hAE t.1 (by rw [mem_sphere_zero_iff_norm.mp t.2]; norm_num)).trans (hb t)

/-- From a supplied Case-A puncture select one wide body carrying both
full continuous fillings. The longitude agrees with the straight entry on
its outer normal fibers. The meridian agrees with its departure annulus
and has a smooth immersed zero section with finite transverse double points. -/
theorem cdxAstra25_selected_positive_pair_fill
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z) (hClear : V0Stage1ClearV3 ε Z S1)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    ∃ (lo : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN) (j : Fin (B.branch p.1).g),
      (B.branch p.1).puncEquiv j = p.2 ∧ 0 < (B.branch p.1).g ∧
      (∀ y, 3/4 ≤ lo y ∧ lo y < 1) ∧ OutCorTightShellBounds W.old ∧
      let q : S2BPuncIdx Sel := ⟨p.1,(B.branch p.1).puncEquiv j⟩
      let y := (Sel.partner q.1 q.2).1
      let tr := cdxAstra25_oppositeTransition (G := G) V y
      let τ := W.old.τ_star q
      let φ := W.old.φ_star q
      let s := W.old.s_star q
      let e := W.old.ε_s q
      let u := W.old.ε_t0 q
      let v := W.old.ε_t1 q
      let sign := (GN.glued q).sgnV1
      let C := G.C (s2bOppBranch y)
      let F := cdxUltra25_widePlanTEnd W.old q sign
      ∃ (E : R2BChildAEntryBundle (isB := y.2.1.isRight) tr τ φ s e u v sign
             (lo y) ((1 + lo y) / 2) 1)
        (A : C(StandardHandle,M)) (a d : ℝ) (D : C(StandardHandle,M))
        (g : Euc2 → M) (Vg : Set Euc2),
        let Q := r2b_09b_straightEntryMap tr τ φ s e u v sign E.c_Lam
        let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
        e + 3*u < Classical.choose (cdxAstra25_exists_outer_entry_clear_threshold
          (isB := y.2.1.isRight) tr) ∧ 59/64 ≤ a ∧ a < 1 ∧
        (∀ t : attachingRegion, A t.1 = ((B.branch p.1).bA j).map t) ∧
        (∀ t : StandardHandle, 59/64 ≤ ‖t.1.1‖ → A t = C.disc.extMap (Q (handleToEuc4 t))) ∧
        Disjoint (A '' {t : StandardHandle | a ≤ ‖t.1.1‖ ∧ ‖t.1.1‖ < 1})
          (⋃ b, (B.branch b).bodyEnv) ∧
        range A ⊆ C.disc.framing '' handleInterior ∧
        (∀ t : StandardHandle, ‖t.1.1‖ ≤ 117/128 → A t = C.disc.extMap 0) ∧
        HasControlDiameter r (extra05_r1WhitRadius η_fill) (range A) ∧
        Disjoint (range A ∪ range D) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        0 < d ∧ d ≤ 1/16 ∧ IsOpen Vg ∧ ClosedD2 ⊆ Vg ∧
        ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g Vg ∧
        (∀ t : ClosedD2, D (t,⟨0,mem_closedBall_self zero_le_one⟩) = g t.1) ∧
        (∀ t : StandardHandle, 2/3 ≤ ‖t.1.1‖ →
          D t = L (euc2ProdToEuc4 ((3/2:ℝ) • t.1.1,t.2.1))) ∧
        (∀ t : attachingRegion, D t.1 = ((B.branch p.1).bB j).map t) ∧
        range D = g '' ClosedD2 ∪ L '' cdx25B_annulus ∧
        HasControlDiameter r (extra05_r1CapRadius η_fill) (range D) ∧
        Disjoint (D '' {t : StandardHandle | 2/3 ≤ ‖t.1.1‖ ∧ ‖t.1.1‖ < 1})
          (cdxUltra25_directChildCarrierObs B p.1) ∧
        Disjoint (D '' {t : StandardHandle | 2/3 ≤ ‖t.1.1‖})
          (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
        (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
        {t : Euc2 × Euc2 | t.1 ∈ ClosedD2 ∧ t.2 ∈ ClosedD2 ∧
          t.1 ≠ t.2 ∧ g t.1 = g t.2}.Finite ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∃ t : ClosedD2, ‖t.1‖ < 1 ∧ g t.1 ∉ F '' swarmParTorusOpenDom) ∧
        (∀ w : ClosedD2, D (⟨0,mem_closedBall_self zero_le_one⟩,w) = g 0) ∧
        (¬ ∃ U ∈ 𝓝 ((⟨0,mem_closedBall_self zero_le_one⟩,⟨0,mem_closedBall_self zero_le_one⟩) : StandardHandle), InjOn A U) ∧
        ¬ ∃ U ∈ 𝓝 ((⟨0,mem_closedBall_self zero_le_one⟩,⟨0,mem_closedBall_self zero_le_one⟩) : StandardHandle), InjOn D U := by
  obtain ⟨lo,ρ,V,W,GN,B,j,hj,hpos,hlo,hTight,hEntry,_⟩ :=
    cdx25B_positive_wide_both_entries hFull hCr hClear hCase p
  refine ⟨lo,ρ,V,W,GN,B,j,hj,hpos,hlo,hTight,?_⟩
  intro q y tr τ φ s e u v sign C F
  obtain ⟨E,hgap,hb,a,ha,ha',htail⟩ := hEntry
  obtain ⟨A,hAs,hAb,hAE,hconst,hAc,hAZ⟩ := actual_longitude_fill B p j E hb
  obtain ⟨d,D,g,Vg,hd,hd',hgO,hgs,hg,hcore,hcoll,hDb,hDr,hDc,hDZ,hCS,hDS,hI,hT,hfin,hint,hDzero,hDnoloc⟩ :=
    cdxAstra25_positive_meridian_handle B p.1 j
  refine ⟨E,A,a,d,D,g,Vg,hgap,ha,ha',hAb,hAE,?_,hAs,hconst,hAc,hAZ.union_left hDZ,
    hd,hd',hgO,hgs,hg,hcore,hcoll,hDb,hDr,hDc,hCS,hDS,hI,hT,hfin,hint,?_,hDzero,?_,hDnoloc⟩
  · apply disjoint_left.mpr
    rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
    rw [hAE t (ha.trans ht)]
    exact htail (handleToEuc4 t) (by rwa [fst_handle]) (by rwa [fst_handle])
      (by rw [snd_handle]; exact norm_le_one_of_closedD2 _)
  · let f : C(ClosedD2,M) := ⟨fun t => g t.1,
        hg.continuousOn.comp_continuous continuous_subtype_val fun t => hgs t.2⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hExit⟩ := cdxAstra25_positive_childB_exit_clearance B p.1 j
    apply hExit f
    intro t ht
    let v : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
    let z : attachingRegion := ⟨(t,v),mem_sphere_zero_iff_norm.mpr ht⟩
    exact ⟨v,(hcore t).symm.trans (hDb z)⟩
  · apply not_locally_injective_on_collapsed_fibre
    intro w
    exact (hconst _ (by change ‖(0 : Euc2)‖ ≤ 117/128; norm_num)).trans
      (hconst _ (by change ‖(0 : Euc2)‖ ≤ 117/128; norm_num)).symm

#print axioms cdxAstra25_straight_entry_continuous_completion
#print axioms cdxAstra25_selected_positive_pair_fill

end Poincare4DModern.Core
