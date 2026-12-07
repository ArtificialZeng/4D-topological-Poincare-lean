import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04A_TightGlobalShellPlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36_SelectedLimitGlobalPlan4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_04B0`: Tight Wide Global Shell Plans
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B0_TightWidePlan4D`)

Builds wide Case-A global shell plans `W : CdxUltra25WideGlobalPlan Sel V ρ_B` over `OutCor_04A`
(`OutCorTightShellBounds` + `outCor_exists_globalShellPlan_tight`) that simultaneously certify:
- sharp angular/tilt/radial separation bounds (`OutCorTightShellBounds W.old`),
- an arbitrary pre-selected positive torus-indexed normal-expansion ceiling
  `b : SwarmStage1ParPunctureIdx S1 → ℝ` (for downstream `ChildA`/`ChildB` entry/exit margins), and
- full Stage-1 external obstacle clearance under the selected compact unit-normal limit guard
  `cdxUltra25_selectedLimitClear Sel` (or `V0Stage1ClosedLocalFillClear S1`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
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
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

/-- Tight wide global plan with an arbitrary positive torus-indexed normal-expansion ceiling `b`
and exported `OutCorTightShellBounds W.old`. -/
theorem outCor_exists_wideGlobalPlan_tight_with_margin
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
      OutCorTightShellBounds W.old ∧
      ∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  let t (p : S2BPuncIdx Sel) : T := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  have hFixed (j : T) :=
    cdxUltra25_exists_wideCaseA_fixed_clear hFull hCr hClear hExt sep j.1 j.2.1 j.2.2
  choose a₁ ha₁ hFix using hFixed
  obtain ⟨a₂, ha₂, hPw⟩ := cdxUltra25_exists_wideCaseA_family_pw S1
  obtain ⟨a₃, ha₃, _, _, _, hZcl, hZclear⟩ := cdxUltra25_highBand_closed_neighborhood_family G
  let Z : Set M := ⋃ j : T, (S1.t j.1).torusMap j.2.1 '' Metric.cthickening (a₃ j) cdxUltra25_highBandTorus
  let a (j : T) := min (min (a₁ j) (a₂ j)) (min (a₃ j) (b j))
  have ha (j : T) : 0 < a j := lt_min (lt_min (ha₁ j) (ha₂ j)) (lt_min (ha₃ j) (hb j))
  obtain ⟨Plan, hsmall, hTight⟩ := outCor_exists_globalShellPlan_tight Qv hLift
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
    exact mem_iUnion.mpr ⟨j, _, cdxUltra25_widePinchedA_changed_mem_highBand
      (Plan.hp_params p) s (hTight.htilt p) (hsa₃ p) hz hD, rfl⟩
  have hZ_core (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint Z (Set.range (G.C x).disc.core) :=
    hZclear.mono_right (fun _ hx => mem_iUnion.mpr ⟨x, Or.inl hx⟩)
  refine ⟨{
    old := Plan
    tilt := hTight.htilt
    Z := Z
    hZclosed := hZcl
    hZclear := hZclear
    band_sub := by
      intro p
      dsimp only
      rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.mpr ⟨t p, z, Metric.cthickening_mono (hsa₃ p) _ hz, rfl⟩
    changed := hChanged
    regular := fun p s => hFix (t p) (Plan.hp_params p) s (hTight.htilt p) (hsa₁ p)
    shell_pw := by
      intro p q hpq s u
      let signs (x : S2BPuncIdx Sel) : Bool := if x = p then s else u
      have h := hPw t Plan.τ_star Plan.φ_star Plan.s_star Plan.ε_s Plan.ε_t0 Plan.ε_t1 signs
        Plan.hp_params hTight.htilt hsa₂ hTight.hrad_sep hpq
      simpa [Function.onFun, cdxUltra25_widePlanTEnd, signs, hpq.symm, t] using h
    core_far := by
      intro p s
      rw [Set.disjoint_left]
      rintro _ hCore ⟨z, hz, rfl⟩
      by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
      · apply Set.disjoint_left.mp (Plan.hCore_disj_far p s) hCore
        rw [← Set.image_comp]
        exact ⟨z, hz, heq.symm⟩
      · exact Set.disjoint_left.mp (hZ_core _)
          (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz.1) heq) hCore
    core_other := by
      intro p s x hx
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hCore
      by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
      · exact Set.disjoint_left.mp (Plan.hShell_disj_otherCap p s x hx) ⟨z, hz, heq.symm⟩ hCore
      · exact Set.disjoint_left.mp (hZ_core x)
          (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz) heq) hCore
  }, hTight, hsb⟩

/-- Tight wide global plan under the compact unit-normal limit guard `cdxUltra25_selectedLimitClear Sel`
AND an arbitrary positive torus-indexed normal-expansion ceiling `b`. -/
theorem outCor_exists_wideGlobalPlan_tight_limitClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      OutCorTightShellBounds W.old ∧
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      (∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hMargins (t : T) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p, hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h
      rw [hp] at h
      obtain ⟨a, ha, hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a, ha, fun _ _ => hS⟩
    · exact ⟨1, one_pos, fun p hp => (he ⟨p, hp⟩).elim⟩
  choose a ha hSpec using hMargins
  obtain ⟨W, hTight, hsmall⟩ := outCor_exists_wideGlobalPlan_tight_with_margin hFull hCr hClear hExt hCaseA
    hρB_cl hρB_disj (fun j => min (a j) (b j)) (fun j => lt_min (ha j) (hb j))
  refine ⟨W, hTight, fun p => (hsmall p).trans_le (min_le_right _ _), fun p s => ?_⟩
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
  have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
    hSpec t p rfl (W.old.hp_params p) s (W.tilt p) ((hsmall p).trans_le (min_le_left _ _))
  have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
    (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
  have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
    by_cases hl : l = t.1
    · rw [hl]
      exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
    · exact hTarget.mono_right
        ((Set.image_subset_range _ _).trans (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
  exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1

/-- Tight wide global plan under `V0Stage1ClosedLocalFillClear S1` and arbitrary ceiling `b`. -/
theorem outCor_exists_wideGlobalPlan_tight_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      OutCorTightShellBounds W.old ∧
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      (∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) :=
  outCor_exists_wideGlobalPlan_tight_limitClear hFull hCr hClear hExt
    (cdxUltra25_selectedLimitClear_of_closedLoc hClosed) hCaseA hρB_cl hρB_disj b hb

#print axioms outCor_exists_wideGlobalPlan_tight_with_margin
#print axioms outCor_exists_wideGlobalPlan_tight_limitClear
#print axioms outCor_exists_wideGlobalPlan_tight_closedLoc

end Poincare4DModern.Core
