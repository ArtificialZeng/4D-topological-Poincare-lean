import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16L_SelectedPlanLongitudeReady4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_TightLimitPlan4D

/-! Simultaneous limit-obstacle and ChildA entry margins on one selected
tight wide plan. This is the plan interface consumed by the selected-body
construction; no unrelated second plan is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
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

theorem cdx25p1_exists_limit_clear_wide_plan_longitude_ready
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hr_lo : ∀ t, max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3/4 : ℝ) ≤ r_lo t ∧ r_lo t < 1) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      (∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) ∧
      ∀ p : S2BPuncIdx Sel,
        let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        ∀ {Ψ F_start : Euc4 → M} {L R_cap ε_cap r_H : ℝ}
          (GN : SwarmV5.SwarmGluedNeckFamily Ψ F_start (cdxUltra25_widePlanTEnd W.old p)
            L R_cap ε_cap r_H)
          {ρ : ℝ}, 0 < ρ → ρ ≤ GN.ρ_max →
          ∀ (Body : Extra05ESub25BodyData G)
            (Q : Extra05ESub25PuncturedBody G p.1),
            Body.branch p.1 = .punctured Q →
            ∀ j : Fin Q.g, Q.torusMap j = GN.torusMap ρ →
              Q.target j = (Sel.partner p.1 p.2).1 →
              let Mopp := r2bChildAMOppCap sep (r2bChildATargetLabel sep (Q.target j)) (Q.target j).2.1.isRight
              ∃ F : Euc4 → Euc4,
                (∃ U : Set Euc4, IsOpen U ∧ cdx25p1_standardEntryAnnulus ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
                (∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F z)) ∧
                Set.InjOn F cdx25p1_standardEntryAnnulus ∧
                (∀ z ∈ cdx25p1_standardEntryAnnulus,
                  r_lo t < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
                  ‖euc4SndCLM (F z)‖ ≤ 3/4 ∧ (euc4SndCLM (F z)) 1 < 0) ∧
                (∀ q : attachingRegion, Mopp.disc.extMap (F (handleToEuc4 q.1)) = (Q.bA j).map q) ∧
                (∀ q : StandardHandle, 29/32 ≤ ‖(q.1 : Euc 2)‖ → ‖(q.1 : Euc 2)‖ < 1 →
                  ∀ z, Mopp.disc.extMap (F (handleToEuc4 q)) ∉ (Body.branch z).bodyEnv) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hMargins (t : T) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p,hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h
      rw [hp] at h
      obtain ⟨a,ha,hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a,ha,fun _ _ => hS⟩
    · exact ⟨1,one_pos,fun p hp => (he ⟨p,hp⟩).elim⟩
  choose a ha hSpec using hMargins
  obtain ⟨W,hsmall,hEntry⟩ := cdx25p1_exists_tight_wide_plan_longitude_ready_with_margin
    hFull hCr hClear hExt hA hρB_cl hρB_disj a ha r_lo hr_lo
  refine ⟨W,?_,hEntry⟩
  intro p s
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
  have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
    hSpec t p rfl (W.old.hp_params p) s (W.tilt p) (hsmall p)
  have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
    (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l,h⟩)))
  have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
    by_cases hl : l = t.1
    · rw [hl]
      exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
    · exact hTarget.mono_right ((Set.image_subset_range _ _).trans (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
  exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1

#print axioms cdx25p1_exists_limit_clear_wide_plan_longitude_ready
end Poincare4DModern.Core
