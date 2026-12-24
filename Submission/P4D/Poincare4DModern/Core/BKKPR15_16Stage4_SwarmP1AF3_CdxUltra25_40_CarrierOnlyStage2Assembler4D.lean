import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_28_WideBodyFromCaseA4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_02_TopCapTransferAndAssembler4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A new direct Stage-2 assembler preserving exact children, with actual
local-fill grope carrier avoidance in place of avoidance of the entire
local-fill open or closed puncture ball. The final frozen handoff only
uses the former. All other branch fields are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

structure CdxUltra25CarrierBranchResolution
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  branchA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j) (S1.T k).stage.toThickened.thickening
  branchB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j) (S1.T k).stage.toThickened.thickening
  parBodies_pw :
    Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) =>
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).bodyEnv | .inr j, h => (branchB x.1 j h).bodyEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)
  parBody_disj_foreign_stage1 : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (branchA k j h).bodyEnv (S1.T l).stage.toThickened.thickening ∧
      Disjoint (branchB k j h).bodyEnv (S1.T l).stage.toThickened.thickening
  /-- Only actual local-fill grope carriers are needed by the final handoff. -/
  par_disj_localFill : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv) (s2bLocalFillGropeUnion S1) ∧
    Disjoint ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv) (s2bLocalFillGropeUnion S1)
  parOpenCaps_disj_stage1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (branchA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
    Disjoint (branchB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening
  /-- **Obstruction 2 Repair**: open caps of branch `x` avoid body of every **DISTINCT** branch `y ≠ x`!
  The diagonal `x = y` is handled automatically by `SmoothModelGrope4D.child_openCaps_disj_body`. -/
  parOpenCaps_disj_otherParBodies :
    ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq), x ≠ y →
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
def CdxUltra25CarrierBranchResolution.totalBodyEnv
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift} (R : CdxUltra25CarrierBranchResolution S1 η_branch)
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
def CdxUltra25CarrierBranchResolution.totalOpenCapsEnv
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift} (R : CdxUltra25CarrierBranchResolution S1 η_branch)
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

theorem cdxUltra25_stage2_of_carrier_branches_with_children
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hLoopLe : ∀ t, stage4LoopFillRadius_A3 η t ≤ η_branch t)
    (R : CdxUltra25CarrierBranchResolution S1 η_branch) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch,
      (∀ k j, (S2.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) ∧
      (∀ k j, (S2.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (R.hG_eq k))),
        Extra05EBranchChildrenMatch (R.branchA k j h) (S2.GA k j) ∧
        Extra05EBranchChildrenMatch (R.branchB k j h) (S2.GB k j)) := by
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
        (¬ S1.isParTorus k (j.cast (R.hG_eq k)) →
          GA.carrier ⊆ s2bLocalFillGropeUnion S1 ∧ GB.carrier ⊆ s2bLocalFillGropeUnion S1) ∧
        (∀ l, (GA.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GA.childB l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childB l).disc.doublePoints.Finite) ∧
        (∀ h : S1.isParTorus k (j.cast (R.hG_eq k)),
          Extra05EBranchChildrenMatch (R.branchA k j h) GA ∧
          Extra05EBranchChildrenMatch (R.branchB k j h) GB) := by
    let j0 : Fin (S1.C k).g := j.cast (R.hG_eq k)
    have hcast : j0.cast (R.hG_eq k).symm = j := Fin.ext rfl
    by_cases hpar : S1.isParTorus k j0
    · obtain ⟨GA, hGA_b, hGA_o, hGA_s, hfAA, hfAB, hChA⟩ :=
        extra05E_pushedCapBranchData_build_with_children (R.branchA k j hpar)
          ((S1.T k).stage.toThickened.basisA_subset j)
      obtain ⟨GB, hGB_b, hGB_o, hGB_s, hfBA, hfBB, hChB⟩ :=
        extra05E_pushedCapBranchData_build_with_children (R.branchB k j hpar)
          ((S1.T k).stage.toThickened.basisB_subset j)
      refine ⟨GA, GB, hGA_s, hGB_s, ?_, ?_, ?_, ?_, fun hn => False.elim (hn hpar),
        fun hn => (hn hpar).elim, hfAA, hfAB, hfBA, hfBB, fun _ => ⟨hChA, hChB⟩⟩
      · unfold CdxUltra25CarrierBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp; exact hGA_b; exact (hp hpar).elim
      · unfold CdxUltra25CarrierBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp; exact hGB_b; exact (hp hpar).elim
      · unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp; exact hGA_o; exact (hp hpar).elim
      · unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp; exact hGB_o; exact (hp hpar).elim
    · obtain ⟨hTh, hA_eq, hB_eq⟩ := hStage1_props k
      cases hk : S1.kind k j0 with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill V fill htor_eq hret hoth _ _ _ =>
        have hbA : fill.bA = (S1.T k).stage.toThickened.basisA j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbA_map p; have h2 := hA_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        have hbB : fill.bB = (S1.T k).stage.toThickened.basisB j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbB_map p; have h2 := hB_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        let GA := SwarmV5.grope1CastBoundary hbA fill.GA
        let GB := SwarmV5.grope1CastBoundary hbB fill.GB
        have hGA_car : GA.carrier = fill.GA.carrier := SwarmV5.grope1CastBoundary_carrier hbA fill.GA
        have hGB_car : GB.carrier = fill.GB.carrier := SwarmV5.grope1CastBoundary_carrier hbB fill.GB
        have hGA_body : GA.bodyCarrier = fill.GA.bodyCarrier := SwarmV5.grope1CastBoundary_bodyCarrier hbA fill.GA
        have hGB_body : GB.bodyCarrier = fill.GB.bodyCarrier := SwarmV5.grope1CastBoundary_bodyCarrier hbB fill.GB
        have hGA_open : GA.openCapsCarrier = fill.GA.openCapsCarrier := SwarmV5.grope1CastBoundary_openCapsCarrier hbA fill.GA
        have hGB_open : GB.openCapsCarrier = fill.GB.openCapsCarrier := SwarmV5.grope1CastBoundary_openCapsCarrier hbB fill.GB
        refine ⟨GA, GB, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
          SwarmV5.grope1CastBoundary_finiteA hbA fill.GA fill.hGA_finA,
          SwarmV5.grope1CastBoundary_finiteB hbA fill.GA fill.hGA_finB,
          SwarmV5.grope1CastBoundary_finiteA hbB fill.GB fill.hGB_finA,
          SwarmV5.grope1CastBoundary_finiteB hbB fill.GB fill.hGB_finB,
          fun h => False.elim (hpar h)⟩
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
        · unfold CdxUltra25CarrierBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGA_body]; exact subset_union_left.trans fill.hGA_sub
        · unfold CdxUltra25CarrierBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGB_body]; exact subset_union_left.trans fill.hGB_sub
        · unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGA_open]; exact (SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub
        · unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGB_open]; exact (SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub
        · rw [hGA_car, hGB_car]; exact fill.hGA_GB_disj
        · rw [hGA_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGA_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub)
        · rw [hGB_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGB_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub)
        · rw [hGA_car]
          intro y hy
          refine mem_iUnion.mpr ⟨⟨k,j0⟩,?_⟩
          simp only [hk]
          exact Or.inl hy
        · rw [hGB_car]
          intro y hy
          refine mem_iUnion.mpr ⟨⟨k,j0⟩,?_⟩
          simp only [hk]
          exact Or.inr hy
  choose GA GB hSeamA hSeamB hBodyA hBodyB hOpenA hOpenB hLocExtra hLocCarrier hfAA hfAB hfBA hfBB hChildren using hBuild
  have hBodyA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GA k a).bodyCarrier ⊆ (R.branchA k a h).bodyEnv :=
    fun k a h => by have := hBodyA k a; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GB k a).bodyCarrier ⊆ (R.branchB k a h).bodyEnv :=
    fun k a h => by have := hBodyB k a; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hBodyA k a; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hBodyB k a; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GA k a).openCapsCarrier ⊆ (R.branchA k a h).openCapsEnv :=
    fun k a h => by have := hOpenA k a; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GB k a).openCapsCarrier ⊆ (R.branchB k a h).openCapsEnv :=
    fun k a h => by have := hOpenB k a; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hOpenA k a; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hOpenB k a; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenAvoidSelf : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1), Disjoint G.openCapsCarrier G.bodyCarrier := fun G => by
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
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
    · have hne' : (⟨k₁, ⟨i₁, hp1⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 R.hG_eq) ≠ ⟨k₂, ⟨i₂, hp2⟩⟩ := by
        intro h; have hk : k₁ = k₂ := congrArg Sigma.fst h; subst hk
        have hi : i₁ = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2); subst hi; exact hne rfl
      have hdisj := @R.parBodies_pw ⟨k₁, ⟨i₁, hp1⟩⟩ ⟨k₂, ⟨i₂, hp2⟩⟩ hne'
      rcases i₁ with a | a <;> rcases i₂ with b | b
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyB_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyB_par k₂ b hp2)
    · have hpd := R.par_disj_localFill k₁ j₁ hp1
      rcases i₁ with a | a <;> rcases i₂ with b | b
      · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left)
          (subset_union_left.trans (hLocCarrier k₂ b hp2).1)
      · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left)
          (subset_union_left.trans (hLocCarrier k₂ b hp2).2)
      · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left)
          (subset_union_left.trans (hLocCarrier k₂ b hp2).1)
      · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left)
          (subset_union_left.trans (hLocCarrier k₂ b hp2).2)
    · have hpd := R.par_disj_localFill k₂ j₂ hp2
      rcases i₁ with a | a <;> rcases i₂ with b | b
      · exact hpd.1.symm.mono (subset_union_left.trans (hLocCarrier k₁ a hp1).1)
          ((hBodyA_par k₂ b hp2).trans subset_union_left)
      · exact hpd.2.symm.mono (subset_union_left.trans (hLocCarrier k₁ a hp1).1)
          ((hBodyB_par k₂ b hp2).trans subset_union_left)
      · exact hpd.1.symm.mono (subset_union_left.trans (hLocCarrier k₁ a hp1).2)
          ((hBodyA_par k₂ b hp2).trans subset_union_left)
      · exact hpd.2.symm.mono (subset_union_left.trans (hLocCarrier k₁ a hp1).2)
          ((hBodyB_par k₂ b hp2).trans subset_union_left)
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
        | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
        | localFill =>
          cases hk2 : S1.kind k₂ (j₂.cast (R.hG_eq k₂)) with
          | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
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
    branchSmall := fun k i => ?_ }, hBodyA, hBodyB, hOpenA, hOpenB, hChildren⟩
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).1.mono_left (hBodyA_par k a hpar)
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).2.mono_left (hBodyB_par k a hpar)
    · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j.cast (R.hG_eq k))
      cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        simp only [hk] at hlf; rw [(hStage1_props l).1]
        rcases i with a | a
        · exact hlf.mono_left (hBodyA_loc k a hpar)
        · exact hlf.mono_left (hBodyB_loc k a hpar)
  · let j₁ := Sum.elim id id i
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
        · by_cases heq : (⟨k, ⟨i, hp1⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 R.hG_eq) = ⟨l, ⟨i₂, hp2⟩⟩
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
        · have hpd := R.par_disj_localFill k j₁ hp1
          rcases i with a | a <;> rcases i₂ with b | b
          · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right)
              (subset_union_left.trans (hLocCarrier l b hp2).1)
          · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right)
              (subset_union_left.trans (hLocCarrier l b hp2).2)
          · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right)
              (subset_union_left.trans (hLocCarrier l b hp2).1)
          · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right)
              (subset_union_left.trans (hLocCarrier l b hp2).2)
      exact Disjoint.union_right (Disjoint.union_right hS1
        (disjoint_iUnion_right.mpr fun j => hOther (.inl j)))
        (disjoint_iUnion_right.mpr fun j => hOther (.inr j))
    · have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
        by_cases hkl : k = l
        · subst hkl; rcases i with a | a; exact (hLocExtra k a hp1).2.1; exact (hLocExtra k a hp1).2.2
        · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j₁.cast (R.hG_eq k))
          cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
          | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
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
        · have hpd := R.par_disj_localFill l j₂ hp2
          rcases i with a | a <;> rcases i₂ with b | b
          · exact hpd.1.symm.mono
              ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocCarrier k a hp1).1)
              ((hBodyA_par l b hp2).trans subset_union_left)
          · exact hpd.2.symm.mono
              ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocCarrier k a hp1).1)
              ((hBodyB_par l b hp2).trans subset_union_left)
          · exact hpd.1.symm.mono
              ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocCarrier k a hp1).2)
              ((hBodyA_par l b hp2).trans subset_union_left)
          · exact hpd.2.symm.mono
              ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocCarrier k a hp1).2)
              ((hBodyB_par l b hp2).trans subset_union_left)
        · by_cases hkj : (⟨k, j₁.cast (R.hG_eq k)⟩ : Σ m, Fin (S1.C m).g) = ⟨l, j₂.cast (R.hG_eq l)⟩
          · have hk : k = l := congrArg Sigma.fst hkj; subst hk
            have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
            rcases i with a | a <;> rcases i₂ with b | b
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GA k a)
            · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k a hp1).1.mono (SwarmV5.swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k a hp1).1.symm.mono (SwarmV5.swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GB k a)
          · have hloc := S1.localFill_pw k (j₁.cast (R.hG_eq k)) l (j₂.cast (R.hG_eq l)) hkj
            cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
            | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
            | localFill =>
              cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
              | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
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
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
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
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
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
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ _ hsm =>
        rcases i with a | a
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))


#print axioms cdxUltra25_stage2_of_carrier_branches_with_children
end Poincare4DModern.Core
