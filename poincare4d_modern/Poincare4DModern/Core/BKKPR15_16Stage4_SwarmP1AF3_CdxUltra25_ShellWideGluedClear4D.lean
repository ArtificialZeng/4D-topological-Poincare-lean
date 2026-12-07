import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGNInterface4D

/-! Actual glued-shell clearance of every thick punctured torus in the
wide Case-A family. Includes the neck, not just the analytic outer
shell. The conditional plan/selection scope is retained. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

variable {η_arm : ControlRadius}
  (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B)
  (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W)

private lemma cdxUltra25_wideGlued_outer_disj (p : S2BPuncIdx Sel) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (GN.outerShell p)
      (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
        cdxUltra25_fixedShellObs sep t.1 t.2.1) :=
  ((W.regular p (GN.glued p).sgnV1).2.2.2.1).mono_left
    ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))

/-- Full B attaching region and every Stage-1 thickening are avoided by
the entire glued thick punctured torus (including its finger neck). -/
theorem cdxUltra25_wideGlued_shell_clear_fullB_stage1
    (p : S2BPuncIdx Sel) {ρ' : ℝ} (hρ0 : 0 < ρ') (hρle : ρ' ≤ GN.ρ_cap p) :
    Disjoint ((GN.glued p).torusMap ρ' '' modelPuncturedTorus4D)
      (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening)) := by
  have hSub : v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ⊆ s2bZopen Qv S1 := by
    rintro x (hB | hS)
    · rcases mem_iUnion.mp hB with ⟨m,hm⟩
      exact Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m,Or.inr hm⟩))))
    · exact Or.inl (Or.inl hS)
  exact (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right hSub)
    ((cdxUltra25_wideGlued_outer_disj W GN p).mono_right subset_union_left)).mono_left
      (GN.hTorus_sub_neck_outer p hρ0 hρle)

/-- The entire glued shell avoids the exact B-core, A-core, arched
crescent union, and actual local-fill grope carriers. -/
theorem cdxUltra25_wideGlued_shell_clear_round1
    (p : S2BPuncIdx Sel) {ρ' : ℝ} (hρ0 : 0 < ρ') (hρle : ρ' ≤ GN.ρ_cap p) :
    (∀ m, Disjoint ((GN.glued p).torusMap ρ' '' modelPuncturedTorus4D)
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    Disjoint ((GN.glued p).torusMap ρ' '' modelPuncturedTorus4D) (extra05E_crescentUnion Qv) ∧
    Disjoint ((GN.glued p).torusMap ρ' '' modelPuncturedTorus4D) (s2bLocalFillGropeUnion S1) := by
  have hOuter := cdxUltra25_wideGlued_outer_disj W GN p
  have hSub := GN.hTorus_sub_neck_outer p hρ0 hρle
  refine ⟨fun m => ?_,?_,?_⟩
  · exact (Disjoint.union_left (GN.hKneck_disj_MA1_exact p m)
      (hOuter.mono_right fun _ hx => Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m,hx⟩))))).mono_left hSub
  · exact (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right subset_union_right)
      (hOuter.mono_right fun _ hx => Or.inr (Or.inr hx))).mono_left hSub
  · exact (Disjoint.union_left (GN.hKneck_disj_localFill p)
      (hOuter.mono_right fun _ hx => Or.inr (Or.inl (Or.inl (Or.inr hx))))).mono_left hSub

/-- Pairwise disjointness of every glued thick torus family with
independent permissible thinning parameters. -/
theorem cdxUltra25_wideGlued_shell_pairwise
    (ρ' : S2BPuncIdx Sel → ℝ) (hρ0 : ∀ p, 0 < ρ' p) (hρle : ∀ p, ρ' p ≤ GN.ρ_cap p) :
    Pairwise fun p q => Disjoint
      ((GN.glued p).torusMap (ρ' p) '' modelPuncturedTorus4D)
      ((GN.glued q).torusMap (ρ' q) '' modelPuncturedTorus4D) := by
  intro p q hne
  exact (Disjoint.union_left (Disjoint.union_right (GN.hKneck_pw hne)
    (GN.hKneck_disj_outer_ne p q hne)) (Disjoint.union_right
      (GN.hKneck_disj_outer_ne q p hne.symm).symm (GN.hOuter_pw hne))).mono
    (GN.hTorus_sub_neck_outer p (hρ0 p) (hρle p))
    (GN.hTorus_sub_neck_outer q (hρ0 q) (hρle q))

/-- Literal analytic outer-shell budget at both the stage input and
branch radii; the arm/neck envelope is separate. -/
theorem cdxUltra25_wideGlued_outer_small (p : S2BPuncIdx Sel) :
    HasControlDiameter r η (GN.outerShell p) ∧ HasControlDiameter r η_branch (GN.outerShell p) := by
  have hSub := (GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom)
  exact ⟨((W.regular p (GN.glued p).sgnV1).2.2.2.2.1).mono hSub,
    ((W.regular p (GN.glued p).sgnV1).2.2.2.2.2).mono hSub⟩

#print axioms cdxUltra25_wideGlued_shell_clear_fullB_stage1
#print axioms cdxUltra25_wideGlued_shell_clear_round1
#print axioms cdxUltra25_wideGlued_shell_pairwise
#print axioms cdxUltra25_wideGlued_outer_small

end Poincare4DModern.Core
