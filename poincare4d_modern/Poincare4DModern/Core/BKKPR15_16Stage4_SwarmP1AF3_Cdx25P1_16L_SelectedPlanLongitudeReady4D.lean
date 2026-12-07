import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16K_SelectedStandardLongitudeEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_TightWidePlan4D

/-! The entry thresholds inhabit the actual selected tight wide plan:
choose them before the shell parameters and keep the same target chart.
A matching literal glued branch then has a standard longitude entrance
without any additional smallness assumption on the chosen plan. -/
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

omit [SecondCountableTopology M] in
private lemma cdx25p1_gluedFamily_transport
    {Ψ F_start : Euc4 → M} {L R_cap ε_cap r_H : ℝ}
    {T₁ T₂ : Bool → Euc4 → M}
    (h : T₁ = T₂)
    (GN : SwarmV5.SwarmGluedNeckFamily Ψ F_start T₁ L R_cap ε_cap r_H) :
    ∃ GN' : SwarmV5.SwarmGluedNeckFamily Ψ F_start T₂ L R_cap ε_cap r_H,
      GN'.torusMap = GN.torusMap ∧ GN'.ρ_max = GN.ρ_max := by
  subst T₂
  exact ⟨GN,rfl,rfl⟩

/-- A body-compatible selected plan whose per-puncture standard entry
can be realized on every actual matching glued branch. -/
theorem cdx25p1_exists_tight_wide_plan_longitude_ready_with_margin
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t)
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hr_lo : ∀ t, max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3/4 : ℝ) ≤ r_lo t ∧ r_lo t < 1) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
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
  let y (t : SwarmV5.SwarmStage1ParPunctureIdx S1) := s2bBranchOfTor sep.hG_eq t true
  have hy (t) : (y t).2.1.isRight = true := s2bBranchOfTor_isRight _ _ _
  have hEntry (t) := cdx25p1_selected_caseA_standard_longitude_entry hClear V (y t) (hy t)
    (hr_lo t).1 (hr_lo t).2
  choose a ha hE using hEntry
  obtain ⟨W,hsmall,hTight⟩ := cdxUltra25_exists_wideGlobalPlan_with_tight_margin
    hFull hCr hClear hExt hA hρB_cl hρB_disj (fun t => min (a t) (b t))
      (fun t => lt_min (ha t) (hb t))
  refine ⟨W,fun p => (hsmall p).trans_le (min_le_right _ _),?_⟩
  intro p
  dsimp only
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  have ht : s2bParBranchTorusIdx (y t) = t := s2bParBranchTorusIdx_branchOfTor _ _ _
  have hTarget : s2bOppBranch (y t) = (Sel.partner p.1 p.2).1 := by
    dsimp only [y]
    rw [s2bOppBranch_branchOfTor]
    have he := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) (t := t) rfl
    rw [hA p] at he
    exact he.symm
  intro Ψ F_start L R_cap ε_cap r_H GN ρ hρ hρm Body Q hQ j hT hTargetQ
  have hEnd : cdxUltra25_widePlanTEnd W.old p =
      (fun sgn => (S1.t (s2bParBranchTorusIdx (y t)).1).torusMap
        (s2bParBranchTorusIdx (y t)).2.1 ∘
        cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
          (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn) := by
    rw [ht]
    rfl
  obtain ⟨GN',hMap,hMax⟩ := cdx25p1_gluedFamily_transport hEnd GN
  exact hE t (W.old.hp_params p) (hTight p).2.1 (hTight p).2.2.1 (hTight p).2.2.2
    ((hsmall p).trans_le (min_le_left _ _)) GN' hρ (hMax.symm ▸ hρm) Body p.1 Q hQ j
    (hT.trans (congrArg (fun f : ℝ → Euc4 → M => f ρ) hMap).symm)
    (hTargetQ.trans hTarget.symm)

theorem cdx25p1_exists_tight_wide_plan_longitude_ready
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hr_lo : ∀ t, max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3/4 : ℝ) ≤ r_lo t ∧ r_lo t < 1) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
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
  obtain ⟨W,_,h⟩ := cdx25p1_exists_tight_wide_plan_longitude_ready_with_margin
    hFull hCr hClear hExt hA hρB_cl hρB_disj (fun _ => 1) (fun _ => one_pos) r_lo hr_lo
  exact ⟨W,h⟩

#print axioms cdx25p1_exists_tight_wide_plan_longitude_ready_with_margin
#print axioms cdx25p1_exists_tight_wide_plan_longitude_ready
end Poincare4DModern.Core
