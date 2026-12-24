import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_TightWidePlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_WideBoundaryLimitGuard4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGNInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reserve a closed ChildA corridor before the selected wide shell
parameters are chosen. The existing wide-plan high-band guard can be
enlarged without changing the shell maps; the existing glued-neck
constructor then automatically keeps its necks off the reservation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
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

/-- Avoid the same arbitrary closed corridor for every sufficiently
small Case-A shell at a Stage-1 torus, uniformly in all admissible
angles. The compact limiting shell is inside the Stage-1 thickening. -/
theorem cdx25p1_wide_shell_reserve_closed_off_stage1
    (Z : Set M) (hZ : IsClosed Z)
    (hStage : ∀ k, Disjoint Z (S1.T k).stage.toThickened.thickening)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) Z := by
  have hS : (S1.t t.1).torusMap t.2.1 '' cdxUltra25_wideBoundaryLimit ⊆
      (S1.T t.1).stage.toThickened.thickening := by
    rintro _ ⟨z,hz,rfl⟩
    rw [S1.stage1_thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨t.2.1,z,
      (cdxUltra25_wideBoundaryLimit_subset_exposed hz).1,rfl⟩)
  exact cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1 hZ ((hStage t.1).symm.mono_left hS)

/-- Enlarge the switch-region obstacle by a reserved closed corridor
without changing any existing shell maps or bounds. -/
def cdx25p1_widePlan_reserve (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
    (Z : Set M) (hZ : IsClosed Z)
    (hCore : Disjoint Z (cdxUltra25_genericCoreSeamUnion G)) :
    CdxUltra25WideGlobalPlan Sel V ρ_B :=
  { W with
    Z := W.Z ∪ Z
    hZclosed := W.hZclosed.union hZ
    hZclear := W.hZclear.union_left hCore
    band_sub := fun p => (W.band_sub p).trans subset_union_left
    changed := fun p s z hz h => Or.inl (W.changed p s z hz h) }

/-- Reserve a closed corridor off the Stage-1 and generic core/seam
unions in the actual selected tight wide-plan witness. In addition to
the producer's small-angle data, preserve any external per-torus
threshold, e.g. the prechosen longitude-entry margin. Every matching
glued neck subsequently avoids the same corridor via its existing
high-band guard. -/
theorem cdx25p1_exists_wide_plan_reserve_childA_corridor
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (Z : Set M) (hZ : IsClosed Z)
    (hStage : ∀ k, Disjoint Z (S1.T k).stage.toThickened.thickening)
    (hCore : Disjoint Z (cdxUltra25_genericCoreSeamUnion G))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      Z ⊆ W.Z ∧
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      (∀ p, 0 < W.old.τ_star p ∧ |W.old.τ_star p| ≤ 1/32 ∧
        |W.old.φ_star p| ≤ 1/64 ∧ |W.old.s_star p| ≤ 1/64) ∧
      (∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom) Z) ∧
      (∀ GN : CdxUltra25WideGluedNeckAndOuterData W, ∀ p {ρ'}, 0 < ρ' → ρ' ≤ GN.ρ_cap p →
        Disjoint ((GN.glued p).torusMap ρ' '' modelPuncturedTorus4D) Z) := by
  classical
  choose a ha hAvoid using fun t => cdx25p1_wide_shell_reserve_closed_off_stage1 Z hZ hStage t
  obtain ⟨W,hsmall,hTight⟩ := cdxUltra25_exists_wideGlobalPlan_with_tight_margin (V := V)
    hFull hCr hClear hExt hCaseA hρB_cl hρB_disj
    (fun t => min (a t) (b t)) (fun t => lt_min (ha t) (hb t))
  let W' := cdx25p1_widePlan_reserve W Z hZ hCore
  have hsub : Z ⊆ W'.Z := subset_union_right
  have hRaw (p : S2BPuncIdx Sel) (s : Bool) :
      Disjoint (cdxUltra25_widePlanTEnd W'.old p s '' swarmParTorusOpenDom) Z :=
    hAvoid (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W.old.hp_params p) s (W.tilt p)
      ((hsmall p).trans_le (min_le_left _ _))
  refine ⟨W',hsub,fun p => (hsmall p).trans_le (min_le_right _ _),hTight,hRaw,?_⟩
  intro GN p ρ' hρ hρm
  refine (Disjoint.union_left ((GN.hKneck_disj_highBand p).mono_right hsub)
    ((hRaw p (GN.glued p).sgnV1).mono_left ((GN.hOuter_sub_shell p).trans
      (Set.image_mono swarmFullThickTorus4D_subset_openDom)))).mono_left
    (GN.hTorus_sub_neck_outer p hρ hρm)

#print axioms cdx25p1_wide_shell_reserve_closed_off_stage1
#print axioms cdx25p1_widePlan_reserve
#print axioms cdx25p1_exists_wide_plan_reserve_childA_corridor
end Poincare4DModern.Core
