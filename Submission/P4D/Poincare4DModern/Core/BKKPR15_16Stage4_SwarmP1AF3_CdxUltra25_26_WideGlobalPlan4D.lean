import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlanInterface4D

set_option maxSynthPendingDepth 3

noncomputable section

/-! Select all wide-chart margins before the original global shell plan. -/
set_option autoImplicit false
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
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

set_option maxHeartbeats 3000000 in
theorem cdxUltra25_exists_wideGlobalPlan_with_margin
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      ∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  let t (p : S2BPuncIdx Sel) : T := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  have hFixed (j : T) := cdxUltra25_exists_wideCaseA_fixed_clear hFull hCr hClear hExt sep j.1 j.2.1 j.2.2
  choose a₁ ha₁ hFix using hFixed
  obtain ⟨a₂,ha₂,hPw⟩ := cdxUltra25_exists_wideCaseA_family_pw S1
  obtain ⟨a₃,ha₃,_,_,_,hZcl,hZclear⟩ := cdxUltra25_highBand_closed_neighborhood_family G
  let Z : Set M := ⋃ j : T, (S1.t j.1).torusMap j.2.1 '' Metric.cthickening (a₃ j) cdxUltra25_highBandTorus
  let a (j : T) := min (min (a₁ j) (a₂ j)) (min (a₃ j) (b j))
  have ha (j : T) : 0 < a j := lt_min (lt_min (ha₁ j) (ha₂ j)) (lt_min (ha₃ j) (hb j))
  obtain ⟨Plan,hsmall,hTilt,hSep⟩ := cdxUltra25_exists_globalShellPlan_small Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hClear sep G Sel V hρB_cl hρB_disj a ha
  have hsa₁ (p : S2BPuncIdx Sel) : Plan.ε_s p < a₁ (t p) :=
    (hsmall p).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsa₂ (p : S2BPuncIdx Sel) : Plan.ε_s p < a₂ (t p) :=
    (hsmall p).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsa₃ (p : S2BPuncIdx Sel) : Plan.ε_s p ≤ a₃ (t p) :=
    (hsmall p).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsb (p : S2BPuncIdx Sel) : Plan.ε_s p < b (t p) :=
    (hsmall p).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hChanged (p : S2BPuncIdx Sel) (s : Bool) (z : Euc4) (hz : z ∈ swarmParTorusOpenDom)
      (hne : cdxUltra25_widePlanTEnd Plan p s z ≠ s2bPlanTEnd Plan p s z) :
      cdxUltra25_widePlanTEnd Plan p s z ∈ Z := by
    let j := t p
    have hD : cdxUltra25_widePinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) s z ≠
        s2bShellPinched false (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
          (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) s z := by
      intro h
      apply hne
      unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
      simp only [Function.comp_apply, hCaseA p, h]
    exact mem_iUnion.mpr ⟨j,_,cdxUltra25_widePinchedA_changed_mem_highBand
      (Plan.hp_params p) s (hTilt p) (hsa₃ p) hz hD,rfl⟩
  have hZ_core (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint Z (Set.range (G.C x).disc.core) :=
    hZclear.mono_right (fun _ hx => mem_iUnion.mpr ⟨x,Or.inl hx⟩)
  refine ⟨{
    old := Plan
    tilt := hTilt
    Z := Z
    hZclosed := hZcl
    hZclear := hZclear
    band_sub := ?_
    changed := hChanged
    regular := ?_
    shell_pw := ?_
    core_far := ?_
    core_other := ?_ }, ?_⟩
  · intro p
    dsimp only
    rintro _ ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨t p,z,Metric.cthickening_mono (hsa₃ p) _ hz,rfl⟩
  · intro p s
    exact hFix (t p) (Plan.hp_params p) s (hTilt p) (hsa₁ p)
  · intro p q hpq s u
    let signs (x : S2BPuncIdx Sel) : Bool := if x = p then s else u
    have h := hPw t Plan.τ_star Plan.φ_star Plan.s_star Plan.ε_s Plan.ε_t0 Plan.ε_t1 signs
      Plan.hp_params hTilt hsa₂ hSep hpq
    simpa [Function.onFun, cdxUltra25_widePlanTEnd, signs, hpq.symm, t] using h
  · intro p s
    rw [Set.disjoint_left]
    rintro _ hCore ⟨z,hz,rfl⟩
    by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
    · apply Set.disjoint_left.mp (Plan.hCore_disj_far p s) hCore
      rw [← Set.image_comp]
      exact ⟨z,hz,heq.symm⟩
    · exact Set.disjoint_left.mp (hZ_core _) (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz.1) heq) hCore
  · intro p s x hx
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hCore
    by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
    · exact Set.disjoint_left.mp (Plan.hShell_disj_otherCap p s x hx) ⟨z,hz,heq.symm⟩ hCore
    · exact Set.disjoint_left.mp (hZ_core x) (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz) heq) hCore

  · exact hsb

set_option maxHeartbeats 1000000 in
theorem cdxUltra25_exists_wideGlobalPlan
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)) :
    Nonempty (CdxUltra25WideGlobalPlan Sel V ρ_B) := by
  obtain ⟨W,_⟩ := cdxUltra25_exists_wideGlobalPlan_with_margin hFull hCr hClear hExt hCaseA hρB_cl hρB_disj
    (fun _ => 1) (fun _ => by norm_num)
  exact ⟨W⟩

#print axioms cdxUltra25_exists_wideGlobalPlan_with_margin
#print axioms cdxUltra25_exists_wideGlobalPlan
end Poincare4DModern.Core
