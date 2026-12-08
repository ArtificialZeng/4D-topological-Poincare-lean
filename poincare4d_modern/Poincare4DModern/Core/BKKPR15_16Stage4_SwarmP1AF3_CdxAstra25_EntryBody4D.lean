import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16G_CaseAGluedEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryCutoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryGap4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04C_DirectWideAndLongitudeReady4D

/-! Clearance of the straightened entry near the longitude of a matched glued body. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Choose the target collar radius and shell ceiling before choosing the glued family.
Every matching literal body then admits a tail on which the original straightened
entry clears the entire union of bodies, including its own retained punctured base. -/
theorem cdxAstra25_straight_entry_body_tail
    {T : Euc4 → M} {Vi : Set Euc4} {K' : Set M} {b : FramedDiskBoundary M K'}
    {C : SmoothCap4D b} (tr : S2BCollarTransition T Vi C true)
    (hVi : IsOpen Vi) (hModel : modelPuncturedTorus4D ⊆ Vi) (hInj : Set.InjOn T Vi)
    {r₀ : ℝ} (hr₀ : 1 / 2 ≤ r₀) (hr₁ : r₀ < 1) :
    ∃ r' δ : ℝ, r₀ ≤ r' ∧ r' < 1 ∧ 0 < δ ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < δ →
        ∀ {Ψ F_start : Euc4 → M} {L R_cap ε_cap r_H : ℝ}
          (GN : SwarmV5.SwarmGluedNeckFamily Ψ F_start
            (fun sgn => T ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) L R_cap ε_cap r_H)
          {ρ : ℝ}, 0 < ρ → ρ ≤ GN.ρ_max →
          ∀ {lo hi tol : ℝ}, r' ≤ lo →
            ∀ (E : R2BChildAEntryBundle (isB := false) tr τ φ s ε_s ε_t0 ε_t1 GN.sgnV1 lo hi tol)
              (Body : Extra05ESub25BodyData G)
              (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
              (Q : Extra05ESub25PuncturedBody G x), (Body.branch x).bodyEnv = (Extra05ESub25BodyBranch.punctured Q).bodyEnv →
              ∀ j : Fin Q.g, Q.torusMap j = GN.torusMap ρ →
                let F := r2b_09b_straightEntryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 GN.sgnV1 E.c_Lam
                let Z_body : Set M := ⋃ y, (Body.branch y).bodyEnv
                ∃ a : ℝ, 59 / 64 ≤ a ∧ a < 1 ∧
                  ∀ z : Euc4, a ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
                    C.disc.extMap (F z) ∉ Z_body := by
  obtain ⟨r',hlo,hr',hband⟩ := cdx25p1_exists_longitude_fixedBand_radius tr hr₀ hr₁
  obtain ⟨δ,hδ,hViShell⟩ := cdx25p1_wide_shell_ceiling_in_open Vi hVi hModel
  refine ⟨r',δ,hlo,hr',hδ,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp htilt hε Ψ F_start L R_cap ε_cap r_H GN ρ hρ hρm
    lo hi tol hlo' E Body x Q hQ j hT
  let S := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 GN.sgnV1
  let Shell := (T ∘ S) '' swarmFullThickTorus4D
  let F := r2b_09b_straightEntryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 GN.sgnV1 E.c_Lam
  let f : Euc4 → M := C.disc.extMap ∘ F
  have hShellVi : S '' swarmFullThickTorus4D ⊆ Vi := hViShell hp htilt hε GN.sgnV1
  have hOuter (z : Euc4) (hz : z ∈ modelPuncturedTorus4D)
      (hout : ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5/16)) :
      Q.torusMap j z ∈ Shell := by
    rw [hT]
    exact cdx25p1_glued_exterior_sub_shell GN hρ hρm z hz hout
  obtain ⟨Zown,hOwnClosed,hOwnDisj,hOwnCover⟩ := cdx25p1_caseA_own_remainder Q j Shell hOuter
  let Zforeign := ⋃ y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y ≠ x},
    (Body.branch y.1).bodyEnv
  have hForeignClosed : IsClosed Zforeign :=
    ((r2b_bodyEnv_lf Body).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun y => (r2b_bodyBranch_isCompact Body y.1).isClosed)
  have hBA : Set.range (Q.bA j).map ⊆ (Body.branch x).bodyEnv := by
    rw [hQ]
    exact cdx25p1_body_bA_subset (.punctured Q) j
  have hForeignDisj : Disjoint (Set.range (Q.bA j).map) Zforeign :=
    disjoint_iUnion_right.mpr fun y => (Body.bodies_pw y.2.symm).mono_left hBA
  have hBdy (q : attachingRegion) : f (handleToEuc4 q.1) = (Q.bA j).map q := by
    change C.disc.extMap (F (handleToEuc4 q.1)) = _
    rw [E.hQ_bdy, Q.hbA_eq j q, hT, GN.hbasisA_eq hρ hρm q]
    exact congrArg T (cdxUltra25_widePinchedA_basisA_eq hp GN.sgnV1 q).symm
  have hAtt : s2bAttachingCompact ⊆ E.U_Q := fun z hz =>
    E.hKent_UQ ⟨by rw [hz.1]; norm_num, hz.1.le,hz.2⟩
  have hf : ContinuousOn f E.U_Q :=
    C.disc.contMDiff_extMap.continuous.comp_continuousOn E.hQ_cd.continuousOn
  obtain ⟨b',_,hb',hTail⟩ := cdx25p1_entry_near_boundary_clear_closed f E.U_Q E.hUQ_open hf hAtt
    (hOwnClosed.union hForeignClosed) (fun q =>
      fun hm => Set.disjoint_left.mp (hOwnDisj.union_right hForeignDisj) ⟨q,(hBdy q).symm⟩ hm)
  refine ⟨max (59/64) b',le_max_left _ _,max_lt (by norm_num) hb',?_⟩
  intro z hz hz1 hv hm
  have hz59 := (le_max_left (59/64) b').trans hz
  have hBounds := E.hQ_bounds z (by linarith) hz1.le hv
  have hExit := (hBounds.2.2.2.2 hz1).1 hz59
  have hBand := hband (F z) (hlo'.trans_lt hBounds.1) hBounds.2.1.le
    (hBounds.2.2.1.le.trans (by norm_num))
  have hNoShell : f z ∉ Shell := by
    rintro ⟨p,hp',he⟩
    have he' : S p = tr.H (F z) :=
      hInj (hShellVi ⟨p,hp',rfl⟩) (tr.hV_sub_inj (tr.hH_mapsTo hExit.1))
        (he.trans (tr.hGH _ hExit.1).symm)
    exact hExit.2 ((cdx25p1_bumped_image_mem_iff_of_fixedBand τ φ s ε_s ε_t0 ε_t1 GN.sgnV1
      swarmFullThickTorus4D _ hBand.2.le).2.mp ⟨p,hp',he'⟩)
  let p : StandardHandle :=
    (⟨euc4FstCLM z,mem_closedBall_zero_iff.mpr hz1.le⟩,⟨euc4SndCLM z,mem_closedBall_zero_iff.mpr hv⟩)
  have heq : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  have hNoClosed := hTail p ((le_max_right (59/64) b').trans hz)
  rw [heq] at hNoClosed
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hm
  by_cases hyx : y = x
  · subst y
    rw [hQ] at hy
    exact (hOwnCover hy).elim hNoShell (fun h => hNoClosed (Or.inl h))
  · exact hNoClosed (Or.inr (mem_iUnion.mpr ⟨⟨y,hyx⟩,hy⟩))

/-- A closed lower-annulus check suffices once the open outer tail clears the bodies. -/
theorem cdxAstra25_entry_body_of_compact_lower
    {N : Type*} {f : Euc4 → N} {Z : Set N} {a : ℝ}
    (lower : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ a →
      ‖euc4SndCLM z‖ ≤ 1 → f z ∉ Z)
    (tail : ∀ z : Euc4, a ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 →
      ‖euc4SndCLM z‖ ≤ 1 → f z ∉ Z) :
    ∀ z : Euc4, 29 / 32 < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 →
      ‖euc4SndCLM z‖ ≤ 1 → f z ∉ Z := by
  intro z h₀ h₁ hv
  exact (le_total ‖euc4FstCLM z‖ a).elim (fun h => lower z h₀.le h hv) (fun h => tail z h h₁ hv)

open private outCor_directWide_own_remainder from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04C_DirectWideAndLongitudeReady4D

private abbrev Branch := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- One Case-A wide body simultaneously supports actual R2B longitude entries with
all-body-clear outer tails. The caller chooses the minimum target radius and tolerance.
Construction raises that radius and selects the shell widths before the body is chosen. -/
theorem cdxAstra25_exists_wideBody_with_clear_straight_tails
    {Sel : Extra05EPunctureSelection G}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z) (hClear : V0Stage1ClearV3 ε Z S1)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (r₀ tol : Branch (sep := sep) → ℝ)
    (hr₀ : ∀ y, 3 / 4 ≤ r₀ y ∧ r₀ y < 1) (htol : ∀ y, 0 < tol y) :
    ∃ (lo : Branch (sep := sep) → ℝ) (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ) (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN),
      (∀ y, r₀ y ≤ lo y ∧ lo y < 1) ∧ OutCorTightShellBounds W.old ∧
      ∀ x (j : Fin (B.branch x).g),
        let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
        let y := (Sel.partner p.1 p.2).1
        let tr := cdxAstra25_oppositeTransition (G := G) V y
        let τ := W.old.τ_star p
        let φ := W.old.φ_star p
        let s := W.old.s_star p
        let e := W.old.ε_s p
        let u := W.old.ε_t0 p
        let v := W.old.ε_t1 p
        let sign := (GN.glued p).sgnV1
        ∃ E : R2BChildAEntryBundle (isB := y.2.1.isRight) tr τ φ s e u v sign
            (lo y) ((1 + lo y) / 2) (tol y),
          let F := r2b_09b_straightEntryMap tr τ φ s e u v sign E.c_Lam
          let f := (G.C (s2bOppBranch y)).disc.extMap ∘ F
          e + 3 * u < Classical.choose (cdxAstra25_exists_outer_entry_clear_threshold
            (isB := y.2.1.isRight) tr) ∧
          (∀ q : attachingRegion, f (handleToEuc4 q.1) = ((B.branch x).bA j).map q) ∧
          ∃ a : ℝ, 59 / 64 ≤ a ∧ a < 1 ∧
            ∀ z : Euc4, a ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
              f z ∉ ⋃ b, (B.branch b).bodyEnv := by
  classical
  obtain ⟨ρ,_,hρcl,hρdisj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hClear.1
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  let tr (y : Branch (sep := sep)) := cdxAstra25_oppositeTransition (G := G) V y
  have radial (y : Branch (sep := sep)) := cdx25p1_exists_longitude_fixedBand_radius (tr y)
    (show 1 / 2 ≤ r₀ y by linarith [(hr₀ y).1]) (hr₀ y).2
  choose lo hlo hlo' hband using radial
  have thresholds (y : Branch (sep := sep)) :=
    r2b_09c_exists_entry_bundle_threshold (isB := y.2.1.isRight) (tr y)
      ((hr₀ y).1.trans (hlo y))
      (show lo y < (1 + lo y) / 2 by linarith [hlo' y])
      (show (1 + lo y) / 2 < 1 by linarith [hlo' y]) (htol y)
  choose δ hδ hEntry using thresholds
  have shellThreshold (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :=
    cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  choose c hc hInV using shellThreshold
  let gap (y : Branch (sep := sep)) := Classical.choose
    (cdxAstra25_exists_outer_entry_clear_threshold (isB := y.2.1.isRight) (tr y))
  have hgap (y : Branch (sep := sep)) : 0 < gap y := (Classical.choose_spec
    (cdxAstra25_exists_outer_entry_clear_threshold (isB := y.2.1.isRight) (tr y))).1
  let b (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :=
    let y := s2bBranchOfTor sep.hG_eq t false
    min (min (δ y) (gap y) / 2) (c t)
  obtain ⟨W,hTight,hSmall⟩ := outCor_exists_wideGlobalPlan_tight_with_margin
    (V := V) hFull hCr hClear.1 hClear.2.1 hCase hρcl hρdisj b (fun t => lt_min (half_pos (lt_min (hδ _) (hgap _))) (hc t))
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCase
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear.1 hClear.2.1 sep G Sel V hρcl hρdisj W GN hCase
  refine ⟨lo,ρ,V,W,GN,B,fun y => ⟨hlo y,hlo' y⟩,hTight,?_⟩
  intro x j
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  have hy : y.2.1.isRight = false := hCase p
  have hyt : y = s2bBranchOfTor sep.hG_eq t false := by
    have h := s2b_eq_branchOfTor_of_torusIdx (y := y) (t := t) rfl
    rwa [hy] at h
  have hs : W.old.ε_s p < min (δ y) (gap y) / 2 := by
    rw [hyt]
    exact (hSmall p).trans_le (min_le_left _ _)
  have hp := W.old.hp_params p
  have hsize : W.old.ε_s p + 3 * W.old.ε_t0 p < min (δ y) (gap y) := by
    linarith only [hs,hp.hεs0,hp.hεt0_le,hp.hεt1_le]
  let sg := (GN.glued p).sgnV1
  obtain ⟨E⟩ := hEntry y hp (hTight.hτ_tight p) (hTight.hφ_tight p) (hTight.hs_tight p)
    (hsize.trans_le (min_le_left _ _)) sg
  let S := cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
    (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sg
  let Shell := cdxUltra25_widePlanTEnd W.old p sg '' swarmFullThickTorus4D
  let F := r2b_09b_straightEntryMap (tr y) (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
    (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sg E.c_Lam
  let f : Euc4 → M := (G.C (s2bOppBranch y)).disc.extMap ∘ F
  have hBdy (q : attachingRegion) : f (handleToEuc4 q.1) = ((B.branch x).bA j).map q :=
    (E.hQ_bdy q).trans (((B.branch x).hbA_eq j q).trans
      (cdxUltra25_wideGlued_basisA_old_eq W GN p (hCase p)
        (B.branch x).hρx0 ((B.branch x).hρx_le j) q)).symm
  refine ⟨E,hsize.trans_le (min_le_right _ _),hBdy,?_⟩
  have hShellVi : S '' swarmFullThickTorus4D ⊆ V.V_inj t :=
    hInV t hp (W.tilt p) ((hSmall p).trans_le (min_le_right _ _)) sg
  obtain ⟨Zown,hOwnClosed,hOwnDisj,hOwnCover⟩ := outCor_directWide_own_remainder (B.branch x) j
  let Zforeign := ⋃ k : {k : Branch (sep := sep) // k ≠ x}, (B.branch k.1).bodyEnv
  have hForeignClosed : IsClosed Zforeign := (B.hBody_lf.comp_injective Subtype.val_injective).isClosed_iUnion
    fun k => (B.branch k.1).hBody_cpt.isClosed
  have hForeignDisj : Disjoint (Set.range ((B.branch x).bA j).map) Zforeign :=
    disjoint_iUnion_right.mpr fun k => (B.hBody_pw k.2.symm).mono_left
      (cdxUltra25_wideBody_basis_sub (B.branch x) j).1
  have hAtt : s2bAttachingCompact ⊆ E.U_Q := fun z hz =>
    E.hKent_UQ ⟨by rw [hz.1]; norm_num, hz.1.le,hz.2⟩
  have hf : ContinuousOn f E.U_Q :=
    (G.C (s2bOppBranch y)).disc.contMDiff_extMap.continuous.comp_continuousOn E.hQ_cd.continuousOn
  obtain ⟨a,_,ha,hNear⟩ := cdx25p1_entry_near_boundary_clear_closed f E.U_Q E.hUQ_open hf hAtt
    (hOwnClosed.union hForeignClosed) (fun q hm =>
      Set.disjoint_left.mp (hOwnDisj.union_right hForeignDisj) ⟨q,(hBdy q).symm⟩ hm)
  refine ⟨max (59/64) a,le_max_left _ _,max_lt (by norm_num) ha,?_⟩
  intro z hz hz1 hv hm
  have hz59 := (le_max_left (59/64) a).trans hz
  have hBounds := E.hQ_bounds z (by linarith) hz1.le hv
  have hExit := (hBounds.2.2.2.2 hz1).1 hz59
  have hBand := hband y (F z) hBounds.1 hBounds.2.1.le (hBounds.2.2.1.le.trans (by norm_num))
  have hNoShell : f z ∉ Shell := by
    rintro ⟨w,hw,he⟩
    have he' : S w = (tr y).H (F z) :=
      V.hVinj_inj t (hShellVi ⟨w,hw,rfl⟩) ((tr y).hV_sub_inj ((tr y).hH_mapsTo hExit.1))
        (he.trans ((tr y).hGH _ hExit.1).symm)
    have hOld := (cdx25p1_bumped_image_mem_iff_of_fixedBand (W.old.τ_star p) (W.old.φ_star p)
      (W.old.s_star p) (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sg
      swarmFullThickTorus4D _ hBand.2.le).2.mp ⟨w,hw,he'⟩
    apply hExit.2
    simpa only [hy] using hOld
  let q : StandardHandle :=
    (⟨euc4FstCLM z,mem_closedBall_zero_iff.mpr hz1.le⟩,⟨euc4SndCLM z,mem_closedBall_zero_iff.mpr hv⟩)
  have heq : handleToEuc4 q = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  have hNoClosed := hNear q ((le_max_right (59/64) a).trans hz)
  rw [heq] at hNoClosed
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hm
  by_cases hkx : k = x
  · subst k
    exact (hOwnCover hk).elim hNoShell (fun h => hNoClosed (Or.inl h))
  · exact hNoClosed (Or.inr (mem_iUnion.mpr ⟨⟨k,hkx⟩,hk⟩))

#print axioms cdxAstra25_exists_wideBody_with_clear_straight_tails
#print axioms cdxAstra25_straight_entry_body_tail
#print axioms cdxAstra25_entry_body_of_compact_lower
end Poincare4DModern.Core
