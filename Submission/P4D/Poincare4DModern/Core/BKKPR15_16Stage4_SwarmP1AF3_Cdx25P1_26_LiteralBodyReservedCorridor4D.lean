import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_24_ReserveChildACorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_23_SelectedWideExactLongitude4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Build the actual selected literal body with an additional reserved
closed ChildA corridor. Only existing shell, neck and body constructors
are used. Full kept-base framing clearance is a separate input;
the selected wide shell and glued-neck clearance are obtained by
the reservation controller. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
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
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- A fixed closed obstacle avoided by the full generic framings is
avoided by their entire core/seam union. This justifies extending the
existing wide-plan high-band guard by that obstacle. -/
theorem cdx25p1_coreSeam_clear_of_framing_clear
    (Z : Set M)
    (hZ : Disjoint Z (⋃ x, Set.range (G.C x).disc.framing)) :
    Disjoint Z (cdxUltra25_genericCoreSeamUnion G) := by
  refine hZ.mono_right ?_
  rintro z hz
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨x,?_⟩
  rcases hx with h | ⟨q,rfl⟩
  · exact (G.C x).disc.range_core_subset h
  · exact ⟨q.1,(G.C x).disc.agrees_boundary q⟩

/-- Positive per-torus margin for actual exterior clearances on the
selected targets. The guard is exactly the master lane's selected-limit
condition; no full exterior-torus disjointness is presumed. -/
theorem cdx25p1_selected_limit_ext_margin
    (hGuard : cdxUltra25_selectedLimitClear Sel) :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ,
      (∀ t, 0 < a t) ∧
      ∀ p : S2BPuncIdx Sel,
        let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
          ∀ sgn : Bool, |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a t →
          Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
            swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  have h (t : T) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
          ∀ sgn : Bool, |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
          Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p,hp⟩ := he
      have hext := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at hext
      rw [hp] at hext
      obtain ⟨a,ha,hA⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) hext
      exact ⟨a,ha,fun _ _ => hA⟩
    · exact ⟨1,one_pos,fun p hp => (he ⟨p,hp⟩).elim⟩
  choose a ha hA using h
  exact ⟨a,ha,fun p => hA _ p rfl⟩

/-- Actual literal selected body, exact original longitude, OutCor
certificate, and complete clearance of the reserved corridor, on the
same witness. Preserve the extra margin b, which can be chosen to
include all longitude-entry thresholds before shell selection. -/
theorem cdx25p1_exists_selectedWide_reserve_corridor
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (Z : Set M) (hZ : IsClosed Z)
    (hStage : ∀ k, Disjoint Z (S1.T k).stage.toThickened.thickening)
    (hFrames : Disjoint Z (⋃ x, Set.range (G.C x).disc.framing))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      (∀ p, D.W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      Disjoint Z (⋃ x, (D.Body.branch x).bodyEnv) := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B,_,hρB_cl,hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨a,ha,hA⟩ := cdx25p1_selected_limit_ext_margin hGuard
  obtain ⟨W,hSub,hSmall,hTight,hRaw,hTorus⟩ :=
    cdx25p1_exists_wide_plan_reserve_childA_corridor (V := V)
      hFull hCr hClear hExt hCaseA hρB_cl hρB_disj Z hZ hStage
      (cdx25p1_coreSeam_clear_of_framing_clear (G := G) Z hFrames)
      (fun t => min (a t) (b t)) (fun t => lt_min (ha t) (hb t))
  have hOuter (p : S2BPuncIdx Sel) (s : Bool) :
      Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
    have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
      hA p (W.old.hp_params p) s (W.tilt p) ((hSmall p).trans_le (min_le_left _ _))
    have hS (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
      (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l,h⟩)))
    have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
      by_cases hl : l = t.1
      · rw [hl]
        exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
      · exact hTarget.mono_right ((Set.image_subset_range _ _).trans
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
    exact cdxUltra25_ext_clear_transfer t.1 hTarget hS hCollar p.1.1
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData
    Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear hExt sep G Sel V hρB_cl hρB_disj W GN hCaseA
  have hOuter' (p : S2BPuncIdx Sel) :
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOuter p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  obtain ⟨Body,hEnv,f,hSel⟩ := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuter' B
    (fun p => (hTight p).2.1) (fun p => (hTight p).2.2.2)
  let D : CdxUltra25SelectedWideBodyData Sel := {
    V := V
    ρ_B := ρ_B
    W := W
    hTight := hTight
    hOpenExt := hOuter
    GN := GN
    hOuterExt := hOuter'
    B := B
    Body := Body
    hEnv := hEnv
    f := f
    hSelected := hSel }
  refine ⟨D,cdx25p1_selectedWide_OutCor_cert D,
    (fun p => (hSmall p).trans_le (min_le_right _ _)),?_⟩
  refine disjoint_iUnion_right.mpr fun x => ?_
  change Disjoint Z (Body.branch x).bodyEnv
  rw [hEnv x,(B.branch x).hBody_eq]
  refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j => ?_)
  · exact hFrames.mono_right ((Set.image_subset_range _ _).trans ((B.branch x).hSub_G.trans
      (Set.subset_iUnion (fun y => Set.range (G.C y).disc.framing) x)))
  · exact (hTorus GN ⟨x,(B.branch x).puncEquiv j⟩ (B.branch x).hρx0
      ((B.branch x).hρx_le j)).symm

#print axioms cdx25p1_coreSeam_clear_of_framing_clear
#print axioms cdx25p1_selected_limit_ext_margin
#print axioms cdx25p1_exists_selectedWide_reserve_corridor
end Poincare4DModern.Core
