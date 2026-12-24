-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 03B: Non-Vacuous Branch Resolution & Routed Assembler
(`BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler`)

Repairs **Obstruction 2** (`parOpenCaps_disj_otherParBodies` strictly for distinct branches `x ≠ y`,
handling `x = y` automatically via `SmoothModelGrope4D.child_openCaps_disj_body`) and combines it
with Module `03A`'s pushed-down hollow-shell branch engine to export:
- `SwarmOblig2BBranchResolution` & `swarm_oblig2B_stage2_of_pushedDown_branches`
- `SwarmOblig2BPushedCapRouteChoice`, `SwarmOblig2BPushedRoutedSpec`, &
  `swarm_oblig2B_branchResolution_of_pushedRoutes`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PushedDownTubingEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ### Section 4: Obstruction 2 Repair — Non-Vacuous Global Branch Resolution & Stage-2 Assembler -/

/-- Index type of `.parallelTorus` Stage-2 branches (A or B) of a Stage-1 handoff `S1`. -/
abbrev SwarmOblig2BParBranchIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g) : Type :=
  Σ k : Qv.Q.S.κ,
    {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
      S1.isParTorus k ((Sum.elim id id i).cast (hG_eq k))}

/-- **Repaired, Non-Vacuous Global Multi-Punctured Stage-2 Resolution Package (`SwarmOblig2BBranchResolution`)**:
Repairs BOTH Obstruction 2 (`parOpenCaps_disj_otherParBodies` strictly for distinct branches `x ≠ y`,
restoring `.embedded` to 100% live status!) AND Obstruction 3 (pushed-down `SwarmOblig2BPushedCapBranchData`)! -/
structure SwarmOblig2BBranchResolution
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  branchA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j) (S1.T k).stage.toThickened.thickening
  branchB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j) (S1.T k).stage.toThickened.thickening
  parBodies_pw :
    Pairwise fun (x y : SwarmOblig2BParBranchIdx S1 hG_eq) =>
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).bodyEnv | .inr j, h => (branchB x.1 j h).bodyEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)
  parBody_disj_foreign_stage1 : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (branchA k j h).bodyEnv (S1.T l).stage.toThickened.thickening ∧
      Disjoint (branchB k j h).bodyEnv (S1.T l).stage.toThickened.thickening
  par_disj_localFill : ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
    (h₁ : S1.isParTorus k₁ (j₁.cast (hG_eq k₁))) (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g),
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint ((branchA k₁ j₁ h₁).bodyEnv ∪ (branchA k₁ j₁ h₁).openCapsEnv) LB ∧
        Disjoint ((branchB k₁ j₁ h₁).bodyEnv ∪ (branchB k₁ j₁ h₁).openCapsEnv) LB
    | .parallelTorus .. => True
  parOpenCaps_disj_stage1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (branchA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
    Disjoint (branchB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening
  /-- **Obstruction 2 Repair**: open caps of branch `x` avoid body of every **DISTINCT** branch `y ≠ x`!
  The diagonal `x = y` is handled automatically by `SmoothModelGrope4D.child_openCaps_disj_body`. -/
  parOpenCaps_disj_otherParBodies :
    ∀ (x y : SwarmOblig2BParBranchIdx S1 hG_eq), x ≠ y →
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).openCapsEnv | .inr j, h => (branchB x.1 j h).openCapsEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)
  parOwnCollar : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    Disjoint ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)
  parForeignCollar : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
      Disjoint ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap)
  parSmall : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    HasControlDiameter r η_branch ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv) ∧
    HasControlDiameter r η_branch ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)

open Classical in
def SwarmOblig2BBranchResolution.totalBodyEnv
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmOblig2BBranchResolution S1 η_branch)
    (k : Qv.Q.S.κ) (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) :
    Set M :=
  match i with
  | .inl j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then (R.branchA k j h).bodyEnv
      else (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
  | .inr j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then (R.branchB k j h).bodyEnv
      else (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2})

open Classical in
def SwarmOblig2BBranchResolution.totalOpenCapsEnv
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmOblig2BBranchResolution S1 η_branch)
    (k : Qv.Q.S.κ) (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) :
    Set M :=
  match i with
  | .inl j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then (R.branchA k j h).openCapsEnv
      else (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
  | .inr j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then (R.branchB k j h).openCapsEnv
      else (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2})

/-- **Repaired Global Stage-2 Assembler (`swarm_oblig2B_stage2_of_pushedDown_branches`)**:
Assembles ANY `R : SwarmOblig2BBranchResolution S1 η_branch` (mixing `.embedded` and own-Stage-1
pushed-down `.punctured` branches!) into a literal `SwarmTorusStage2BranchHandoff S1 η_branch`! -/
theorem swarm_oblig2B_stage2_of_pushedDown_branches
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (hLoopLe : ∀ t, stage4LoopFillRadius_A3 η t ≤ η_branch t)
    (R : SwarmOblig2BBranchResolution S1 η_branch) :
    ∃ S2 : SwarmTorusStage2BranchHandoff S1 η_branch,
      (∀ k j, (S2.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) ∧
      (∀ k j, (S2.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) := by
  classical
  have hStage1_props (k : Qv.Q.S.κ) :
      (S1.T k).stage.toThickened.thickening =
        S1.B.swarmRetainedBase S1.ρ k ∪ ⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisA (j.cast (R.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisAMap p)) ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisB (j.cast (R.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisBMap p)) := by
    obtain ⟨_, hTh, hA, hB⟩ := S1.stage1_basis_props k
    exact ⟨hTh, hA, hB⟩
  have hBuild (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      ∃ (GA : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisA j) 1)
        (GB : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisB j) 1),
        GA.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening = Set.range ((S1.T k).stage.toThickened.basisA j).map ∧
        GB.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening = Set.range ((S1.T k).stage.toThickened.basisB j).map ∧
        GA.bodyCarrier ⊆ R.totalBodyEnv k (.inl j) ∧
        GB.bodyCarrier ⊆ R.totalBodyEnv k (.inr j) ∧
        GA.openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j) ∧
        GB.openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j) ∧
        (¬ S1.isParTorus k (j.cast (R.hG_eq k)) →
          Disjoint GA.carrier GB.carrier ∧
          Disjoint GA.openCapsCarrier (S1.T k).stage.toThickened.thickening ∧
          Disjoint GB.openCapsCarrier (S1.T k).stage.toThickened.thickening) ∧
        (∀ l, (GA.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GA.childB l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childB l).disc.doublePoints.Finite) := by
    let j0 : Fin (S1.C k).g := j.cast (R.hG_eq k)
    have hcast : j0.cast (R.hG_eq k).symm = j := Fin.ext rfl
    by_cases hpar : S1.isParTorus k j0
    · obtain ⟨GA, hGA_b, hGA_o, hGA_s, hfAA, hfAB⟩ :=
        (R.branchA k j hpar).build ((S1.T k).stage.toThickened.basisA_subset j)
      obtain ⟨GB, hGB_b, hGB_o, hGB_s, hfBA, hfBB⟩ :=
        (R.branchB k j hpar).build ((S1.T k).stage.toThickened.basisB_subset j)
      refine ⟨GA, GB, hGA_s, hGB_s, ?_, ?_, ?_, ?_, fun hn => False.elim (hn hpar), hfAA, hfAB, hfBA, hfBB⟩
      · unfold SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp; exact hGA_b; exact (hp hpar).elim
      · unfold SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp; exact hGB_b; exact (hp hpar).elim
      · unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp; exact hGA_o; exact (hp hpar).elim
      · unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp; exact hGB_o; exact (hp hpar).elim
    · obtain ⟨hTh, hA_eq, hB_eq⟩ := hStage1_props k
      cases hk : S1.kind k j0 with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill V fill htor_eq hret hoth _ _ _ =>
        have hbA : fill.bA = (S1.T k).stage.toThickened.basisA j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbA_map p; have h2 := hA_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        have hbB : fill.bB = (S1.T k).stage.toThickened.basisB j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbB_map p; have h2 := hB_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        let GA := grope1CastBoundary hbA fill.GA
        let GB := grope1CastBoundary hbB fill.GB
        have hGA_car : GA.carrier = fill.GA.carrier := grope1CastBoundary_carrier hbA fill.GA
        have hGB_car : GB.carrier = fill.GB.carrier := grope1CastBoundary_carrier hbB fill.GB
        have hGA_body : GA.bodyCarrier = fill.GA.bodyCarrier := grope1CastBoundary_bodyCarrier hbA fill.GA
        have hGB_body : GB.bodyCarrier = fill.GB.bodyCarrier := grope1CastBoundary_bodyCarrier hbB fill.GB
        have hGA_open : GA.openCapsCarrier = fill.GA.openCapsCarrier := grope1CastBoundary_openCapsCarrier hbA fill.GA
        have hGB_open : GB.openCapsCarrier = fill.GB.openCapsCarrier := grope1CastBoundary_openCapsCarrier hbB fill.GB
        refine ⟨GA, GB, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩,
          grope1CastBoundary_finiteA hbA fill.GA fill.hGA_finA,
          grope1CastBoundary_finiteB hbA fill.GA fill.hGA_finB,
          grope1CastBoundary_finiteA hbB fill.GB fill.hGB_finA,
          grope1CastBoundary_finiteB hbB fill.GB fill.hGB_finB⟩
        · rw [hGA_body, hTh]
          refine subset_antisymm ?_ (fun y hy => ⟨by rw [← hGA_body]; exact (GA.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy, hTh ▸ (S1.T k).stage.toThickened.basisA_subset j hy⟩)
          rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGA_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GA.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGA_seam, hbA] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGA_sub (Or.inl hyB)) hyTor).elim
        · rw [hGB_body, hTh]
          refine subset_antisymm ?_ (fun y hy => ⟨by rw [← hGB_body]; exact (GB.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy, hTh ▸ (S1.T k).stage.toThickened.basisB_subset j hy⟩)
          rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGB_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GB.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGB_seam, hbB] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGB_sub (Or.inl hyB)) hyTor).elim
        · unfold SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGA_body]; exact subset_union_left.trans fill.hGA_sub
        · unfold SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGB_body]; exact subset_union_left.trans fill.hGB_sub
        · unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGA_open]; exact (swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub
        · unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGB_open]; exact (swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub
        · rw [hGA_car, hGB_car]; exact fill.hGA_GB_disj
        · rw [hGA_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGA_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub)
        · rw [hGB_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGB_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub)
  choose GA GB hSeamA hSeamB hBodyA hBodyB hOpenA hOpenB hLocExtra hfAA hfAB hfBA hfBB using hBuild
  have hBodyA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GA k a).bodyCarrier ⊆ (R.branchA k a h).bodyEnv :=
    fun k a h => by have := hBodyA k a; unfold SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GB k a).bodyCarrier ⊆ (R.branchB k a h).bodyEnv :=
    fun k a h => by have := hBodyB k a; unfold SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hBodyA k a; unfold SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hBodyB k a; unfold SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GA k a).openCapsCarrier ⊆ (R.branchA k a h).openCapsEnv :=
    fun k a h => by have := hOpenA k a; unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GB k a).openCapsCarrier ⊆ (R.branchB k a h).openCapsEnv :=
    fun k a h => by have := hOpenB k a; unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hOpenA k a; unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hOpenB k a; unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenAvoidSelf : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1), Disjoint G.openCapsCarrier G.bodyCarrier := fun G => by
    rw [swarmGuide_height1_bodyCarrier_eq]
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inl r)).mono_right (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inr r)).mono_right (subset_union_left.trans subset_union_left))
  have hBodyPw : Pairwise fun (x y : Σ k : Qv.Q.S.κ,
      Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) =>
        Disjoint
          (Sum.elim (fun j => (GA x.1 j).bodyCarrier) (fun j => (GB x.1 j).bodyCarrier) x.2)
          (Sum.elim (fun j => (GA y.1 j).bodyCarrier) (fun j => (GB y.1 j).bodyCarrier) y.2) := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
    let j₁ := Sum.elim id id i₁; let j₂ := Sum.elim id id i₂
    by_cases hp1 : S1.isParTorus k₁ (j₁.cast (R.hG_eq k₁)) <;>
      by_cases hp2 : S1.isParTorus k₂ (j₂.cast (R.hG_eq k₂))
    · have hne' : (⟨k₁, ⟨i₁, hp1⟩⟩ : SwarmOblig2BParBranchIdx S1 R.hG_eq) ≠ ⟨k₂, ⟨i₂, hp2⟩⟩ := by
        intro h; have hk : k₁ = k₂ := congrArg Sigma.fst h; subst hk
        have hi : i₁ = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2); subst hi; exact hne rfl
      have hdisj := @R.parBodies_pw ⟨k₁, ⟨i₁, hp1⟩⟩ ⟨k₂, ⟨i₂, hp2⟩⟩ hne'
      rcases i₁ with a | a <;> rcases i₂ with b | b
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyB_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyB_par k₂ b hp2)
    · have hpd := R.par_disj_localFill k₁ j₁ hp1 k₂ (j₂.cast (R.hG_eq k₂))
      cases hk2 : S1.kind k₂ (j₂.cast (R.hG_eq k₂)) with
      | parallelTorus => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
      | localFill =>
        simp only [hk2] at hpd
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left) (hBodyA_loc k₂ b hp2)
        · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left) (hBodyB_loc k₂ b hp2)
        · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left) (hBodyA_loc k₂ b hp2)
        · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left) (hBodyB_loc k₂ b hp2)
    · have hpd := R.par_disj_localFill k₂ j₂ hp2 k₁ (j₁.cast (R.hG_eq k₁))
      cases hk1 : S1.kind k₁ (j₁.cast (R.hG_eq k₁)) with
      | parallelTorus => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
      | localFill =>
        simp only [hk1] at hpd
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · exact hpd.1.symm.mono (hBodyA_loc k₁ a hp1) ((hBodyA_par k₂ b hp2).trans subset_union_left)
        · exact hpd.2.symm.mono (hBodyA_loc k₁ a hp1) ((hBodyB_par k₂ b hp2).trans subset_union_left)
        · exact hpd.1.symm.mono (hBodyB_loc k₁ a hp1) ((hBodyA_par k₂ b hp2).trans subset_union_left)
        · exact hpd.2.symm.mono (hBodyB_loc k₁ a hp1) ((hBodyB_par k₂ b hp2).trans subset_union_left)
    · by_cases hkj : (⟨k₁, j₁.cast (R.hG_eq k₁)⟩ : Σ k, Fin (S1.C k).g) = ⟨k₂, j₂.cast (R.hG_eq k₂)⟩
      · have hk : k₁ = k₂ := congrArg Sigma.fst hkj; subst hk
        have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
        · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k₁ a hp1).1.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k₁ a hp1).1.symm.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
      · have hloc := S1.localFill_pw k₁ (j₁.cast (R.hG_eq k₁)) k₂ (j₂.cast (R.hG_eq k₂)) hkj
        cases hk1 : S1.kind k₁ (j₁.cast (R.hG_eq k₁)) with
        | parallelTorus => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
        | localFill =>
          cases hk2 : S1.kind k₂ (j₂.cast (R.hG_eq k₂)) with
          | parallelTorus => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill =>
            simp only [hk1, hk2] at hloc
            rcases i₁ with a | a <;> rcases i₂ with b | b
            · exact hloc.mono (hBodyA_loc k₁ a hp1) (hBodyA_loc k₂ b hp2)
            · exact hloc.mono (hBodyA_loc k₁ a hp1) (hBodyB_loc k₂ b hp2)
            · exact hloc.mono (hBodyB_loc k₁ a hp1) (hBodyA_loc k₂ b hp2)
            · exact hloc.mono (hBodyB_loc k₁ a hp1) (hBodyB_loc k₂ b hp2)
  refine ⟨{
    GA := GA, GB := GB, seamA := hSeamA, seamB := hSeamB, branchBodiesDisjoint_global := hBodyPw
    branchBodyDisjointForeignStage1 := fun k l hkl i => ?_
    openCapsAvoidAllBodies := fun k l i => ?_
    finiteAA := hfAA, finiteAB := hfAB, finiteBA := hfBA, finiteBB := hfBB
    branchOwnCollar := fun k i => ?_
    branchForeignCollar := fun k l hkl i => ?_
    branchSmall := fun k i => ?_ }, hBodyA, hBodyB, hOpenA, hOpenB⟩
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).1.mono_left (hBodyA_par k a hpar)
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).2.mono_left (hBodyB_par k a hpar)
    · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j.cast (R.hG_eq k))
      cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        simp only [hk] at hlf; rw [(hStage1_props l).1]
        rcases i with a | a
        · exact hlf.mono_left (hBodyA_loc k a hpar)
        · exact hlf.mono_left (hBodyB_loc k a hpar)
  · -- `openCapsAvoidAllBodies`: uses `hOpenAvoidSelf` on `x = y` and `parOpenCaps_disj_otherParBodies` on `x ≠ y`!
    let j₁ := Sum.elim id id i
    by_cases hp1 : S1.isParTorus k (j₁.cast (R.hG_eq k))
    · have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
        rcases i with a | a
        · exact (R.parOpenCaps_disj_stage1 k l a hp1).1.mono_left (hOpenA_par k a hp1)
        · exact (R.parOpenCaps_disj_stage1 k l a hp1).2.mono_left (hOpenB_par k a hp1)
      have hOther : ∀ (i₂ : Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus),
          Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
            (Sum.elim (fun j => (GA l j).bodyCarrier) (fun j => (GB l j).bodyCarrier) i₂) := by
        intro i₂; let j₂ := Sum.elim id id i₂
        by_cases hp2 : S1.isParTorus l (j₂.cast (R.hG_eq l))
        · by_cases heq : (⟨k, ⟨i, hp1⟩⟩ : SwarmOblig2BParBranchIdx S1 R.hG_eq) = ⟨l, ⟨i₂, hp2⟩⟩
          · have hk : k = l := congrArg Sigma.fst heq; subst hk
            have hi : i = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2); subst hi
            rcases i with a | a
            · exact hOpenAvoidSelf (GA k a)
            · exact hOpenAvoidSelf (GB k a)
          · have hdisj := R.parOpenCaps_disj_otherParBodies ⟨k, ⟨i, hp1⟩⟩ ⟨l, ⟨i₂, hp2⟩⟩ heq
            rcases i with a | a <;> rcases i₂ with b | b
            · exact hdisj.mono (hOpenA_par k a hp1) (hBodyA_par l b hp2)
            · exact hdisj.mono (hOpenA_par k a hp1) (hBodyB_par l b hp2)
            · exact hdisj.mono (hOpenB_par k a hp1) (hBodyA_par l b hp2)
            · exact hdisj.mono (hOpenB_par k a hp1) (hBodyB_par l b hp2)
        · have hpd := R.par_disj_localFill k j₁ hp1 l (j₂.cast (R.hG_eq l))
          cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
          | parallelTorus => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill =>
            simp only [hk2] at hpd
            rcases i with a | a <;> rcases i₂ with b | b
            · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right) (hBodyA_loc l b hp2)
            · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right) (hBodyB_loc l b hp2)
            · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right) (hBodyA_loc l b hp2)
            · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right) (hBodyB_loc l b hp2)
      exact Disjoint.union_right (Disjoint.union_right hS1
        (disjoint_iUnion_right.mpr fun j => hOther (.inl j)))
        (disjoint_iUnion_right.mpr fun j => hOther (.inr j))
    · have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
        by_cases hkl : k = l
        · subst hkl; rcases i with a | a; exact (hLocExtra k a hp1).2.1; exact (hLocExtra k a hp1).2.2
        · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j₁.cast (R.hG_eq k))
          cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
          | parallelTorus => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
          | localFill =>
            simp only [hk1] at hlf; rw [(hStage1_props l).1]
            rcases i with a | a
            · exact hlf.mono_left (hOpenA_loc k a hp1)
            · exact hlf.mono_left (hOpenB_loc k a hp1)
      have hLoc_other : ∀ (i₂ : Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus),
          Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
            (Sum.elim (fun j => (GA l j).bodyCarrier) (fun j => (GB l j).bodyCarrier) i₂) := by
        intro i₂; let j₂ := Sum.elim id id i₂
        by_cases hp2 : S1.isParTorus l (j₂.cast (R.hG_eq l))
        · have hpd := R.par_disj_localFill l j₂ hp2 k (j₁.cast (R.hG_eq k))
          cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
          | parallelTorus => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
          | localFill =>
            simp only [hk1] at hpd
            rcases i with a | a <;> rcases i₂ with b | b
            · exact hpd.1.symm.mono (hOpenA_loc k a hp1) ((hBodyA_par l b hp2).trans subset_union_left)
            · exact hpd.2.symm.mono (hOpenA_loc k a hp1) ((hBodyB_par l b hp2).trans subset_union_left)
            · exact hpd.1.symm.mono (hOpenB_loc k a hp1) ((hBodyA_par l b hp2).trans subset_union_left)
            · exact hpd.2.symm.mono (hOpenB_loc k a hp1) ((hBodyB_par l b hp2).trans subset_union_left)
        · by_cases hkj : (⟨k, j₁.cast (R.hG_eq k)⟩ : Σ m, Fin (S1.C m).g) = ⟨l, j₂.cast (R.hG_eq l)⟩
          · have hk : k = l := congrArg Sigma.fst hkj; subst hk
            have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
            rcases i with a | a <;> rcases i₂ with b | b
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GA k a)
            · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k a hp1).1.mono (swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k a hp1).1.symm.mono (swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GB k a)
          · have hloc := S1.localFill_pw k (j₁.cast (R.hG_eq k)) l (j₂.cast (R.hG_eq l)) hkj
            cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
            | parallelTorus => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
            | localFill =>
              cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
              | parallelTorus => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
              | localFill =>
                simp only [hk1, hk2] at hloc
                rcases i with a | a <;> rcases i₂ with b | b
                · exact hloc.mono (hOpenA_loc k a hp1) (hBodyA_loc l b hp2)
                · exact hloc.mono (hOpenA_loc k a hp1) (hBodyB_loc l b hp2)
                · exact hloc.mono (hOpenB_loc k a hp1) (hBodyA_loc l b hp2)
                · exact hloc.mono (hOpenB_loc k a hp1) (hBodyB_loc l b hp2)
      exact Disjoint.union_right (Disjoint.union_right hS1
        (disjoint_iUnion_right.mpr fun j => hLoc_other (.inl j)))
        (disjoint_iUnion_right.mpr fun j => hLoc_other (.inr j))
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parOwnCollar k a hpar).1.mono_left (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parOwnCollar k a hpar).2.mono_left (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ hown _ _ =>
        rcases i with a | a
        · exact hown.mono_left (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact hown.mono_left (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parForeignCollar k l hkl a hpar).1.mono_left (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parForeignCollar k l hkl a hpar).2.mono_left (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ hfor _ =>
        rcases i with a | a
        · exact (hfor l hkl.symm).mono_left (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact (hfor l hkl.symm).mono_left (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parSmall k a hpar).1.mono (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parSmall k a hpar).2.mono (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ _ hsm =>
        rcases i with a | a
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))

/-! ### Section 5: Repaired Hollow-Shell Routed Stage-2 Spec & Realizer -/

inductive SwarmOblig2BPushedCapRouteChoice
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (S_lower : Set M)
    (η_branch : ControlRadius) where
  | embedded
      (C : SmoothCap4D b)
      (hInj : Function.Injective C.disc.framing)
      (hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
      (hSmall : HasControlDiameter r η_branch (Set.range C.disc.framing))
  | routedPunctured
      (C : SmoothCap4D b) (g : ℕ) (hg : 1 ≤ g)
      (R : Fin g → SwarmOblig2BPushedPunctureRoute Qv hLift C)
      (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
      (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
      (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
      (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
      (hC_punc_lower : Disjoint
        (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (p.1 : Euc 2) ≠ (R j).u_s})
        S_lower)
      (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
      (CA : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := 8 * (R j).α)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (CB : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := -(8 * (R j).α))
          (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
      (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
      (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
      (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
      (hCA_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
      (hCB_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
      (hC_small : HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
      (hEnv_small : ∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv)

namespace SwarmOblig2BPushedCapRouteChoice

def bodyEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {η_branch : ControlRadius}
    (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => Set.range C.disc.framing
  | .routedPunctured C _ _ R .. => Set.range C.disc.framing ∪ ⋃ j, (R j).hollowEnv

def openCapsEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {η_branch : ControlRadius}
    (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => C.disc.framing '' handleInterior
  | .routedPunctured _ _ _ _ _ _ _ _ _ _ CA CB .. =>
      (⋃ j, ⋃ sgn : Bool, swarmTwoRoundOpenCap (CA j sgn)) ∪
      (⋃ j, ⋃ sgn : Bool, swarmTwoRoundOpenCap (CB j sgn))

theorem realize
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {η_branch : ControlRadius}
    (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch) :
    ∃ B : SwarmOblig2BPushedCapBranchData b S_lower,
      B.bodyEnv ⊆ ch.bodyEnv ∧ B.openCapsEnv ⊆ ch.openCapsEnv ∧
      HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv) := by
  cases ch with
  | embedded C hInj hOpen hSm =>
    exact ⟨.embedded C hInj hOpen, Subset.rfl, Subset.rfl,
      hSm.mono (union_subset Subset.rfl (Set.image_subset_range _ _))⟩
  | routedPunctured C g hg R hu_gap hCore hEnv_pw hEnv_K hC_punc hEnv_low
      CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm =>
    obtain ⟨B, sgn, hB_sub, hO_eq, hSm⟩ :=
      swarm_oblig2B_pushed_capBranch_of_routes Qv hLift C hg R hu_gap hCore hEnv_pw hEnv_K
        hC_punc hEnv_low CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm
    refine ⟨B, hB_sub, ?_, hSm⟩
    rw [hO_eq]
    exact union_subset_union
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => swarmTwoRoundOpenCap (CA j s)) (sgn j))
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => swarmTwoRoundOpenCap (CB j s)) (sgn j))

end SwarmOblig2BPushedCapRouteChoice

/-- Repaired, non-vacuous global routed Stage-2 specification fixing ALL THREE Obstructions 1, 2, 3! -/
structure SwarmOblig2BPushedRoutedSpec
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  choiceA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmOblig2BPushedCapRouteChoice Qv hLift (S1.T k).stage.toThickened.thickening
        (b := (S1.T k).stage.toThickened.basisA j) η_branch
  choiceB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmOblig2BPushedCapRouteChoice Qv hLift (S1.T k).stage.toThickened.thickening
        (b := (S1.T k).stage.toThickened.basisB j) η_branch
  parBodies_pw :
    Pairwise fun (x y : SwarmOblig2BParBranchIdx S1 hG_eq) =>
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (choiceA x.1 j h).bodyEnv | .inr j, h => (choiceB x.1 j h).bodyEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (choiceA y.1 j h).bodyEnv | .inr j, h => (choiceB y.1 j h).bodyEnv)
  parBody_disj_foreign_stage1 : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (choiceA k j h).bodyEnv (S1.T l).stage.toThickened.thickening ∧
      Disjoint (choiceB k j h).bodyEnv (S1.T l).stage.toThickened.thickening
  par_disj_localFill : ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
    (h₁ : S1.isParTorus k₁ (j₁.cast (hG_eq k₁))) (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g),
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint ((choiceA k₁ j₁ h₁).bodyEnv ∪ (choiceA k₁ j₁ h₁).openCapsEnv) LB ∧
        Disjoint ((choiceB k₁ j₁ h₁).bodyEnv ∪ (choiceB k₁ j₁ h₁).openCapsEnv) LB
    | .parallelTorus .. => True
  parOpenCaps_disj_stage1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (choiceA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
    Disjoint (choiceB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening
  parOpenCaps_disj_otherParBodies :
    ∀ (x y : SwarmOblig2BParBranchIdx S1 hG_eq), x ≠ y →
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (choiceA x.1 j h).openCapsEnv | .inr j, h => (choiceB x.1 j h).openCapsEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (choiceA y.1 j h).bodyEnv | .inr j, h => (choiceB y.1 j h).bodyEnv)
  parOwnCollar : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((choiceA k j h).bodyEnv ∪ (choiceA k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    Disjoint ((choiceB k j h).bodyEnv ∪ (choiceB k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)
  parForeignCollar : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint ((choiceA k j h).bodyEnv ∪ (choiceA k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
      Disjoint ((choiceB k j h).bodyEnv ∪ (choiceB k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap)

/-- Realizes ANY `SwarmOblig2BPushedRoutedSpec S1 η_branch` into a literal
`SwarmOblig2BBranchResolution S1 η_branch` preserving all coarse body and open-cap envelopes! -/
theorem swarm_oblig2B_branchResolution_of_pushedRoutes
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmOblig2BPushedRoutedSpec S1 η_branch) :
    ∃ R : SwarmOblig2BBranchResolution S1 η_branch,
      R.hG_eq = sp.hG_eq ∧
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        (R.branchA k j h).bodyEnv ⊆ (sp.choiceA k j h).bodyEnv ∧
        (R.branchA k j h).openCapsEnv ⊆ (sp.choiceA k j h).openCapsEnv) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        (R.branchB k j h).bodyEnv ⊆ (sp.choiceB k j h).bodyEnv ∧
        (R.branchB k j h).openCapsEnv ⊆ (sp.choiceB k j h).openCapsEnv) := by
  classical
  have hExA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sp.hG_eq k))) := (sp.choiceA k j h).realize
  have hExB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sp.hG_eq k))) := (sp.choiceB k j h).realize
  choose bA hbA_b hbA_o hbA_sm using hExA
  choose bB hbB_b hbB_o hbB_sm using hExB
  refine ⟨{
    hG_eq := sp.hG_eq, branchA := bA, branchB := bB
    parBodies_pw := fun x y hxy => by
      have h := @sp.parBodies_pw x y hxy
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩
      · exact h.mono (hbA_b k₁ a h₁) (hbA_b k₂ b h₂)
      · exact h.mono (hbA_b k₁ a h₁) (hbB_b k₂ b h₂)
      · exact h.mono (hbB_b k₁ a h₁) (hbA_b k₂ b h₂)
      · exact h.mono (hbB_b k₁ a h₁) (hbB_b k₂ b h₂)
    parBody_disj_foreign_stage1 := fun k l hkl j h =>
      ⟨(sp.parBody_disj_foreign_stage1 k l hkl j h).1.mono_left (hbA_b k j h),
       (sp.parBody_disj_foreign_stage1 k l hkl j h).2.mono_left (hbB_b k j h)⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ => by
      have h := sp.par_disj_localFill k₁ j₁ h₁ k₂ j₂
      cases hk : S1.kind k₂ j₂ with
      | parallelTorus => trivial
      | localFill =>
        simp only [hk] at h
        exact ⟨h.1.mono_left (union_subset_union (hbA_b k₁ j₁ h₁) (hbA_o k₁ j₁ h₁)),
               h.2.mono_left (union_subset_union (hbB_b k₁ j₁ h₁) (hbB_o k₁ j₁ h₁))⟩
    parOpenCaps_disj_stage1 := fun k l j h =>
      ⟨(sp.parOpenCaps_disj_stage1 k l j h).1.mono_left (hbA_o k j h),
       (sp.parOpenCaps_disj_stage1 k l j h).2.mono_left (hbB_o k j h)⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have h := sp.parOpenCaps_disj_otherParBodies x y hxy
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩
      · exact h.mono (hbA_o k₁ a h₁) (hbA_b k₂ b h₂)
      · exact h.mono (hbA_o k₁ a h₁) (hbB_b k₂ b h₂)
      · exact h.mono (hbB_o k₁ a h₁) (hbA_b k₂ b h₂)
      · exact h.mono (hbB_o k₁ a h₁) (hbB_b k₂ b h₂)
    parOwnCollar := fun k j h =>
      ⟨(sp.parOwnCollar k j h).1.mono_left (union_subset_union (hbA_b k j h) (hbA_o k j h)),
       (sp.parOwnCollar k j h).2.mono_left (union_subset_union (hbB_b k j h) (hbB_o k j h))⟩
    parForeignCollar := fun k l hkl j h =>
      ⟨(sp.parForeignCollar k l hkl j h).1.mono_left (union_subset_union (hbA_b k j h) (hbA_o k j h)),
       (sp.parForeignCollar k l hkl j h).2.mono_left (union_subset_union (hbB_b k j h) (hbB_o k j h))⟩
    parSmall := fun k j h => ⟨hbA_sm k j h, hbB_sm k j h⟩ },
    rfl, fun k j h => ⟨hbA_b k j h, hbA_o k j h⟩, fun k j h => ⟨hbB_b k j h, hbB_o k j h⟩⟩

end PushedDownTubingEngine



end SwarmV5

end Poincare4DModern.Core
