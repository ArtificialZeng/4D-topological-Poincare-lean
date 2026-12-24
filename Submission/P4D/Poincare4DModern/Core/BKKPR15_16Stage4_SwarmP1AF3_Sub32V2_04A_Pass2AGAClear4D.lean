import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_03_Assembly_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06A_Sub32Piece2Close4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B1_Stage2GAPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 — Module 04A: Unconditional Pass-2A (`GA`) Global Clearance & Near-Stage-2 Glue
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04A_Pass2AGAClear4D`)

Discharges the entire **`GA` half of Pass 2 (`Sub32Piece3_Pass2Stage2Clear`) UNCONDITIONALLY**
(zero `sorry`, strictly standard 3 axioms), and exports the reusable near-Stage-2 shell/avoidance
glue + ready-to-use `GB` vertical-corridor cap bundle for Pass 2B (`03D3`):

1. **Section 1 — Reusable Near-Stage-2 Shell & `v0Stage4Obs_noCapBdy` Avoidance Glue**:
   - `sub32_GA_avoid_v0Obs_noCapBdy`, `sub32_GB_avoid_v0Obs_noCapBdy`
   - `sub32_sphere_avoid_v0Obs_noCapBdy`, `sub32_sphere_avoid_foreign_S1`
   - `sub32_stage1_openBase_avoid_v0Obs_noCapBdy_noOwnNeck`
   - `sub32_stage1_torus_avoid_v0Obs_noCapBdy`
   - `sub32_s1_lf`, `sub32_s2_lf`, `sub32_K_S2_far_isClosed`
2. **Section 2 — Unconditional Pass-2A Global `GA` Clearance (`sub32_stepC_pass2A_clear_GA_nobB`)**:
   - Invokes compiled `BdyV2_06B1.bdyV2_stage2_GA_family_pushdown_nobB` on all finitely many near
     Stage-2 `GA` branches meeting `{dist (r p₀) (r y) < (11/100) * R}` inside `< (9/20) * R`,
     preserving `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ (⋃ m, S1.T m) ∪ K_S2_far` and clearing
     **ALL** Stage-2 `GA` bodies globally (both near and far) while staying 100% `v6StepDKbB`-free!
3. **Section 3 — Pure Pass-2B (`GB`-Only) Reduction & Ready-To-Use `GB` Corridor Cap Data**:
   - `Sub32Piece3B_Pass2BGBClear`: pure Pass-2B `GB`-only vertical-corridor clearance (`f₂ → f_core`,
     starting from `f₂` avoiding `v0Stage4Obs_noCapBdy ∪ v6StepDKbB ∪ ⋃ S1.T ∪ ⋃ GA ∪ K_GB_far`).
   - `sub32_pass2_of_pass2B_GB : Sub32Piece3B_Pass2BGBClear → Sub32Piece3_Pass2Stage2Clear`.
   - `sub32V3_of_P1_P2_P3B` & `sub3V3_of_P1_P2_P3B`.
   - `sub32_nearGB_corridor_data`: ready-to-use vertical-corridor cap bundle (`BdyV2_06A`) for any
     near `GB` branch `(l, j)` meeting `{dist < (11/100) * R}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Reusable Near-Stage-2 Shell & `v0Stage4Obs_noCapBdy` Avoidance Glue -/

section NearS2Glue

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every Stage-2 `GA` body carrier is disjoint from `v0Stage4Obs_noCapBdy Qv`. -/
lemma sub32_GA_avoid_v0Obs_noCapBdy
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus) :
    Disjoint (S2_r1.GA l j').bodyCarrier (v0Stage4Obs_noCapBdy Qv) := by
  rw [Set.disjoint_left]
  rintro y hy ((hw | hcol) | hns)
  · rw [bdyV2_height1_bodyCarrier_eq] at hy
    exact Set.disjoint_left.mp (S2_r1.GA l j').stage.toThickened.disjoint_K hy hw
  · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml
      exact Set.disjoint_left.mp (S2_r1.branchOwnCollar m (Sum.inl j')) (Or.inl hy) hm
    · exact Set.disjoint_left.mp (S2_r1.branchForeignCollar l m (Ne.symm hml) (Sum.inl j'))
        (Or.inl hy) (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
    exact Set.disjoint_left.mp (W.hS2Body_clear_exact m l j').1 hy
      (extra05_neckSlab_sub_exactDualCore Qv m (W.M_B m) (W.validMB.hCollar m) hm)

/-- Every Stage-2 `GB` body carrier is disjoint from `v0Stage4Obs_noCapBdy Qv`. -/
lemma sub32_GB_avoid_v0Obs_noCapBdy
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus) :
    Disjoint (S2_r1.GB l j').bodyCarrier (v0Stage4Obs_noCapBdy Qv) := by
  rw [Set.disjoint_left]
  rintro y hy ((hw | hcol) | hns)
  · rw [bdyV2_height1_bodyCarrier_eq] at hy
    exact Set.disjoint_left.mp (S2_r1.GB l j').stage.toThickened.disjoint_K hy hw
  · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml
      exact Set.disjoint_left.mp (S2_r1.branchOwnCollar m (Sum.inr j')) (Or.inl hy) hm
    · exact Set.disjoint_left.mp (S2_r1.branchForeignCollar l m (Ne.symm hml) (Sum.inr j'))
        (Or.inl hy) (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
    exact Set.disjoint_left.mp (W.hS2Body_clear_exact m l j').2 hy
      (extra05_neckSlab_sub_exactDualCore Qv m (W.M_B m) (W.validMB.hCollar m) hm)

/-- Every second-sphere core `S'.sphere l` avoids `v0Stage4Obs_noCapBdy Qv`. -/
lemma sub32_sphere_avoid_v0Obs_noCapBdy
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) :
    Disjoint (Set.range (S'.sphere l).core) (v0Stage4Obs_noCapBdy Qv) := by
  rw [Set.disjoint_left]
  rintro y hy ((hw | hcol) | hns)
  · exact Set.disjoint_left.mp (S'.sphere l).disjoint_K ((S'.sphere l).range_core_subset hy) hw
  · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩
    exact Set.disjoint_left.mp (S'.hDisj_collar l m) hy (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
    exact Set.disjoint_left.mp (S'.hDisj_neckSlab l m) hy hm

/-- Every second-sphere core `S'.sphere l` avoids every foreign Stage-1 thickening `S1.T m` (`m ≠ l`). -/
lemma sub32_sphere_avoid_foreign_S1
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (S' : V0SecondSphereFamilyForeignBaseGen η_r1 Qv hLift S1 S2_r1 M_B)
    (l m : Qv.Q.S.κ) (hml : m ≠ l) :
    Disjoint (Set.range (S'.sphere l).core) (S1.T m).stage.toThickened.thickening := by
  rw [Set.disjoint_left, S1.stage1_thickening_eq m]
  rintro y hy (hret | htor)
  · exact Set.disjoint_left.mp (S'.hDisj_foreignBase l m (Ne.symm hml)) hy hret
  · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
    exact Set.disjoint_left.mp (S'.hDisj_tor l m j) hy hj

/-- Every open Stage-1 retained-base point `‖u‖ < 1` hitting `v0Stage4Obs_noCapBdy Qv` must lie in
its own `swarmRound2ModelExactNeckAndSlab Qv l`. -/
lemma sub32_stage1_openBase_avoid_v0Obs_noCapBdy_noOwnNeck
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) {u : Euc 2} (hu1 : ‖u‖ < 1)
    (hret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) (v : ClosedD2)
    (hmem : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ v0Stage4Obs_noCapBdy Qv) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
  have hno := r2b_stage1_base_lt1_avoid_obs_noOwnNeck Qv hLift S1 S2_r1 W l hu1
    (fun m => (hret m).le) v
  rcases hmem with (hw | hcol) | hns
  · exact (hno.1 hw).elim
  · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩
    exact (hno.2.1 m hm).elim
  · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml; exact hm
    · exact (hno.2.2.1 m hml hm).elim

/-- Every Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` avoids `v0Stage4Obs_noCapBdy Qv`. -/
lemma sub32_stage1_torus_avoid_v0Obs_noCapBdy
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (v0Stage4Obs_noCapBdy Qv) := by
  rw [Set.disjoint_left]
  rintro y hy ((hw | hcol) | hns)
  · exact Set.disjoint_left.mp ((S1.t l).htor_K j) hy hw
  · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml; exact Set.disjoint_left.mp (S1.torus_own_collar m j) hy hm
    · exact Set.disjoint_left.mp (S1.torus_foreign_collar l m (Ne.symm hml) j) hy
        (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
    exact Set.disjoint_left.mp (hTorNS m l j) hy hm

/-- Local finiteness of the Stage-1 thickening family `l ↦ (S1.T l).stage.toThickened.thickening`. -/
lemma sub32_s1_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) :
    LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
  (s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1).subset fun _ =>
    subset_union_left.trans subset_union_left

/-- Local finiteness of the Stage-2 body family `m ↦ ⋃ j', GA m j' ∪ GB m j'`. -/
lemma sub32_s2_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) :
    LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier :=
  (s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1).subset fun _ => by
    rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨j', hA | hB⟩
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', hA⟩))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j', hB⟩)

/-- Closedness of the far Stage-2 obstacle `K_S2_far` (all `GA`/`GB` missing `{dist < (11/100) * R}`). -/
lemma sub32_K_S2_far_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (p₀ : M) :
    IsClosed
      (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
        let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
        if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
        then ∅ else B_s2) := by
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  refine ((sub32_s2_lf Qv hLift S1 S2_r1).subset fun l => ?_).isClosed_iUnion fun l =>
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun isB => ?_
  · rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨isB, hb⟩
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      split_ifs at hb
      · exact hb.elim
      · exact Set.mem_iUnion.mpr ⟨j, Or.inl hb⟩
    · simp only [↓reduceIte] at hb
      split_ifs at hb
      · exact hb.elim
      · exact Set.mem_iUnion.mpr ⟨j, Or.inr hb⟩
  · cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
      · exact isClosed_empty
      · exact (S2_r1.GA l j).isCompact_bodyCarrier.isClosed
    · simp only [↓reduceIte]; split_ifs
      · exact isClosed_empty
      · exact (S2_r1.GB l j).isCompact_bodyCarrier.isClosed

/-- Widens a canonical `V0Round1WitnessV3` from `η_r1 = extra05_r1CapRadius η_fill` (`= R/12`) up to
`chainControlRadius (extra05_r2WhitRadius η_fill) 2 _` (`= R/8`), matching `V0SecondSphereFamily`! -/
def sub32_widen_W3_to_chain2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) :
    V0Round1WitnessV3Gen
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
      Qv hLift S1 S2_r1 :=
  have hle : ∀ t : HalfLine,
      extra05_r1CapRadius η_fill t ≤ chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t := fun t => by
    have h3 : extra05_r1CapRadius η_fill t = extra05_r2WhitRadius η_fill t / 12 := by
      unfold extra05_r1CapRadius
      rw [chainControlRadius_eq_div_of_one_lipschitz _ (s32c_r2Whit_one_lipschitz η_fill)]
      norm_num
    rw [h3, s32c_chain2_r2Whit_eq_div]
    linarith [(extra05_r2WhitRadius η_fill).pos t]
  have hMono : ∀ {S : Set M}, HasControlDiameter r (extra05_r1CapRadius η_fill) S →
      HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) S :=
    fun hS x hx y hy => (hS x hx y hy).trans_le (hle (r x))
  { toV2 :=
      { W3.toV2 with
        validMB := { W3.toV2.validMB with hSmall := fun k => hMono (W3.toV2.validMB.hSmall k) }
        hTop_small := fun t => hMono (W3.toV2.hTop_small t)
        hTop_pair := fun k t => by
          obtain ⟨pair, hfillZ⟩ := W3.toV2.hTop_pair k t
          exact ⟨{ pair with
              fill := fun p => by
                obtain ⟨D, hD1, hD2, hD3⟩ := pair.fill p
                exact ⟨D, hD1, hD2, hMono hD3⟩ },
            fun p => by
              obtain ⟨D, hD1, hD2, hD3⟩ := hfillZ p
              exact ⟨D, hD1, hD2, hMono hD3⟩⟩ }
    hGA_openBody_clear_bB := W3.hGA_openBody_clear_bB
    hGB_openBody_clear_bB := W3.hGB_openBody_clear_bB }

end NearS2Glue

/-! ## Section 2: Unconditional Pass-2A Global `GA` Clearance (`BdyV2_06B1`) -/

section Pass2AGAClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional Pass-2A Global `GA` Clearance (`sub32_stepC_pass2A_clear_GA_nobB`)**:
Takes the Pass-1 output `f₁` (avoiding `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ (⋃ m, S1.T m) ∪ K_S2_far`
inside `< (1/4) * R`) and executes `BdyV2_06B1.bdyV2_stage2_GA_family_pushdown_nobB` over all
finitely many near Stage-2 `GA` branches meeting `{dist (r p₀) (r y) < (11/100) * R}`, producing `f₂`
that clears **EVERY** Stage-2 `GA` body globally while staying 100% disjoint from `v6StepDKbB Qv`
inside `< (9/20) * R`! -/
theorem sub32_stepC_pass2A_clear_GA_nobB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B)
    (hSph_capBdy : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_obs : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D)
      (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
          let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
          if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
          then ∅ else B_s2)))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
    let K_GB_far : Set M :=
      ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
        if ((S2_r1.GB l j).bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
        then ∅ else (S2_r1.GB l j).bodyCarrier
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j).bodyCarrier) ∪
          K_GB_far) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < (9 / 20 : ℝ) * R) := by
  intro R K_GB_far
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let K_S2_far : Set M :=
    ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
      let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
      if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else B_s2
  let isNearGA (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Prop :=
    ((S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
  let L_fin := (s32c_finite_stage1_stage2_in_shell Qv hLift S1 S2_r1 p₀).toFinset
  let nearGA_fin : Finset (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) :=
    (L_fin.sigma fun l => Finset.univ).filter fun x => isNearGA x.1 x.2
  have hnearGA_mem : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      isNearGA l j → (⟨l, j⟩ : Σ l, Fin (S1.C l).g) ∈ nearGA_fin := by
    intro l j hN
    rcases hN with ⟨y, hyG, hySh⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ j⟩, ⟨y, hyG, hySh⟩⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨y, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j.cast (S1.stage1_basis_props l).1.symm, hyG⟩)), ?_⟩
    change dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R
    linarith [show dist (r p₀) (r y) < (11 / 100 : ℝ) * R from hySh, hRpos]
  let eGA := nearGA_fin.equivFin.symm
  let N_GA : ℕ := nearGA_fin.card
  let idxGA : Fin N_GA → Σ l : Qv.Q.S.κ, Fin (S1.C l).g := fun a => (eGA a).1
  have hIdx_inj : Function.Injective idxGA := fun a b h =>
    eGA.injective (Subtype.ext h)
  have hIdx_near : ∀ a : Fin N_GA, isNearGA (idxGA a).1 (idxGA a).2 := fun a =>
    (Finset.mem_filter.mp (eGA a).2).2
  have hShell_each : ∀ a : Fin N_GA,
      let l := (idxGA a).1
      let j' : Fin (S1.T l).stage.toThickened.genus := (idxGA a).2.cast (S1.stage1_basis_props l).1.symm
      (∀ y ∈ (S2_r1.GA l j').bodyCarrier, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
      (∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
      (∀ y ∈ Set.range (S'.sphere l).core, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) := fun a => by
    rcases hIdx_near a with ⟨y₁, hy₁G, hy₁Sh⟩
    have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
      Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen
      (idxGA a).1 ((idxGA a).2.cast (S1.stage1_basis_props (idxGA a).1).1.symm) false
      (by simpa using hy₁G) hy₁Sh
    refine ⟨fun y hy => (h920.1 y (by simpa using hy)).trans (by linarith),
      fun y hy => (h920.2.1 y hy).trans (by linarith),
      fun y hy => (h920.2.2 y hy).trans (by linarith)⟩
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_av, hf₂_sh⟩ :=
    bdyV2_stage2_GA_family_pushdown_nobB P.continuous_r
      (c := (9 / 20 : ℝ)) (L := (1 / 12 : ℝ))
      (by norm_num) (by norm_num) s32c_shell_param_ok
      (s32c_r2Whit_lipschitz η_fill)
      Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt S2_r1 (sub32_widen_W3_to_chain2 W3)
      S'.toV0SecondSphereFamilyGen hSph_capBdy
      (sub32_s1_lf Qv hLift S1 S2_r1) (sub32_s2_lf Qv hLift S1 S2_r1)
      idxGA hIdx_inj
      (v0Stage4Obs_noCapBdy_isClosed Qv hLift)
      (sub32_K_S2_far_isClosed Qv hLift S1 S2_r1 p₀)
      (fun a y hy => by
        rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
        rcases Set.mem_iUnion.mp hj'' with ⟨isB, hb⟩
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          split_ifs at hb with hN
          · exact hb.elim
          · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩, Set.mem_iUnion.mpr ⟨fun heq => ?_, hb⟩⟩
            injection heq with hml hjl
            cases hml
            have hj_eq : j'' = (idxGA a).2.cast (S1.stage1_basis_props (idxGA a).1).1.symm :=
              Sum.inl.inj (eq_of_heq hjl)
            rw [hj_eq] at hN
            exact hN (hIdx_near a)
        · simp only [↓reduceIte] at hb
          split_ifs at hb with hN
          · exact hb.elim
          · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩, Set.mem_iUnion.mpr ⟨fun heq => ?_, hb⟩⟩
            injection heq with hml hjl
            cases hml
            exact Sum.inr_ne_inl (eq_of_heq hjl))
      (fun a => sub32_sphere_avoid_v0Obs_noCapBdy Qv hLift S1 S2_r1 S'.toV0SecondSphereFamilyGen (idxGA a).1)
      (fun a m hml => sub32_sphere_avoid_foreign_S1 Qv hLift S1 S2_r1 S' (idxGA a).1 m hml)
      (fun a => (hShell_each a).2.2)
      (fun a u hu hret v hmem => sub32_stage1_openBase_avoid_v0Obs_noCapBdy_noOwnNeck Qv hLift S1 S2_r1 W3.toV2
        (idxGA a).1 hu hret v hmem)
      (fun a => sub32_stage1_torus_avoid_v0Obs_noCapBdy Qv hLift S1 hTorNS (idxGA a).1 (idxGA a).2)
      (fun a => (hShell_each a).2.1)
      (fun a => sub32_GA_avoid_v0Obs_noCapBdy Qv hLift S1 S2_r1 W3.toV2
        (idxGA a).1 ((idxGA a).2.cast (S1.stage1_basis_props (idxGA a).1).1.symm))
      (fun a => (hShell_each a).1)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (fun y hy => (hΦ_shell y hy).trans (by linarith))
      (hΦ_disj_obs.mono_right fun y hy => by
        rcases hy with (((hobs | hbB) | hs1) | hfar)
        · exact Or.inr (Or.inl (Or.inl hobs))
        · rcases Set.mem_iUnion.mp hbB with ⟨m, hm⟩
          exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))
        · exact Or.inr (Or.inl (Or.inr hs1))
        · rcases Set.mem_iUnion.mp hfar with ⟨m, hm⟩
          rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases Set.mem_iUnion.mp hj'' with ⟨isB, hb⟩
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb
            split_ifs at hb
            · exact hb.elim
            · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl (Set.mem_iUnion.mpr ⟨j'', hb⟩)⟩))
          · simp only [↓reduceIte] at hb
            split_ifs at hb
            · exact hb.elim
            · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_iUnion.mpr ⟨j'', hb⟩)⟩)))
      (fun a => hΦ_disj_obs.mono_right fun y hy =>
        Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idxGA a).1, Or.inl (Set.mem_iUnion.mpr
          ⟨(idxGA a).2.cast (S1.stage1_basis_props (idxGA a).1).1.symm, hy⟩)⟩)))
      hf₁_cont hf₁_bdry hf₁_disj
      (fun p hp => (hf₁_shell p hp).trans (by linarith))
  refine ⟨f₂, hf₂_c, hf₂_b, hf₂_av.mono_right ?_, hf₂_sh⟩
  rintro y ((((hobs | hbB) | hs1) | hGA) | hGBf)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hbB)))
  · exact Or.inl (Or.inl (Or.inr hs1))
  · rcases Set.mem_iUnion.mp hGA with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j', hj'⟩
    let j0 : Fin (S1.C l).g := j'.cast (S1.stage1_basis_props l).1
    have hj'_eq : j' = j0.cast (S1.stage1_basis_props l).1.symm := by ext; rfl
    by_cases hN : isNearGA l j0
    · right
      let a : Fin N_GA := nearGA_fin.equivFin ⟨⟨l, j0⟩, hnearGA_mem l j0 hN⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      have hea : idxGA a = ⟨l, j0⟩ := congrArg Subtype.val (nearGA_fin.equivFin.symm_apply_apply _)
      have hcast : (S2_r1.GA (idxGA a).1 ((idxGA a).2.cast (S1.stage1_basis_props (idxGA a).1).1.symm)).bodyCarrier =
          (S2_r1.GA l j').bodyCarrier := by
        rw [hea, ← hj'_eq]
      rw [hcast]; exact hj'
    · left; right
      refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨false, ?_⟩⟩⟩
      have hN' : ¬ ((S2_r1.GA l j').bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty := by
        rwa [hj'_eq]
      change y ∈ if ((S2_r1.GA l j').bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
        then ∅ else (S2_r1.GA l j').bodyCarrier
      rw [ite_eq_right hN']; exact hj'
  · left; right
    rcases Set.mem_iUnion.mp hGBf with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j', hj'⟩
    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨true, ?_⟩⟩⟩
    simpa using hj'

end Pass2AGAClear

/-! ## Section 3: Pure Pass-2B (`GB`-Only) Reduction & Ready-To-Use `GB` Corridor Data -/

section Pass2BReduction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Pure Pass-2B (`GB`-Only) Vertical-Corridor Clearance (`Sub32Piece3B_Pass2BGBClear`)**:
Starting from Pass-2A's output `f₂` (which ALREADY clears `v0Stage4Obs_noCapBdy Qv`, `v6StepDKbB Qv`,
all `S1.T l`, ALL `S2_r1.GA l j`, and all far `S2_r1.GB l j` inside `< (9/20) * R`), clears ONLY
the finitely many remaining near Stage-2 `GB` branches via one-pass vertical-corridor square caps! -/
def Sub32Piece3B_Pass2BGBClear : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Pairwise (fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall) →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
        (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B),
        (∀ m k : Qv.Q.S.κ,
          Disjoint (Set.range (S'.sphere m).core)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
        ∀ (p₀ : M) {ρ_c : ℝ}, 0 < ρ_c → ρ_c < 1 / 4 →
        ∀ {Φ_col : Euc4 → M},
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
            Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
          Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
            (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1) →
          (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
            dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) →
        ∀ (k_self : Qv.Q.S.κ) (φ_F : Euc 2 ≃ₜ Euc 2),
          ContDiff ℝ ∞ φ_F →
          ContDiff ℝ ∞ φ_F.symm →
          ∀ {δ_strip : ℝ}, 0 < δ_strip → δ_strip < ρ_c / 4 →
          φ_F '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip ∧ |p 1| ≤ δ_strip} ⊆
            Metric.ball (0 : Euc 2) (1 / 2) →
          (∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
            Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
              discCoreMap4D (W3.toV2.M_B k_self).disc (φ_F (WithLp.toLp 2 ![s, t]))) →
          (∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
            ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
            discCoreMap4D (W3.toV2.M_B k).disc v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
              k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t])) →
          (∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
            ∀ s : ℝ, |s| < 1 →
            discCoreMap4D (W3.toV2.M_B k).disc v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) →
          (∀ k, k ≠ k_self →
            Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
              (Set.range (W3.toV2.M_B k).disc.core)) →
        let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
        let K_GB_far : Set M :=
          ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
            if ((S2_r1.GB l j).bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
            then ∅ else (S2_r1.GB l j).bodyCarrier
        ∀ {f₂ : Euc 2 → M},
          ContinuousOn f₂ parabLens2D →
          (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
          Disjoint (f₂ '' parabLens2D)
            (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
              (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
              (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j).bodyCarrier) ∪
              K_GB_far) →
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < (9 / 20 : ℝ) * R) →
          ∃ f_core : Euc 2 → M,
            ContinuousOn f_core parabLens2D ∧
            (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
            (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * R) ∧
            Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
            (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W3.toV2.M_B →
              ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_core (v0VertArcPt p τ) ∉ v6StepDKbB Qv)

/-- **Pass-2A + Pass-2B Composition (`sub32_pass2_of_pass2B_GB`)**:
Unconditionally discharges the entire `GA` half of `Sub32Piece3_Pass2Stage2Clear` via
`sub32_stepC_pass2A_clear_GA_nobB`, leaving strictly `Sub32Piece3B_Pass2BGBClear` (`GB` only)! -/
theorem sub32_pass2_of_pass2B_GB
    (hP3B : Sub32Piece3B_Pass2BGBClear) :
    Sub32Piece3_Pass2Stage2Clear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    k_self φ_F hφF_cd hφF_inv δ_strip hδs0 hδs_lt hφF_ball hΦ_sheetF hF_strip_clean
    hG_arc_off_B hCol_clear_foreignMB R K_S2_far f₁ hf₁_c hf₁_b hf₁_d hf₁_sh
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_sh⟩ :=
    sub32_stepC_pass2A_clear_GA_nobB Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
      S2_r1 W3 S' hCapClear p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      hf₁_c hf₁_b hf₁_d hf₁_sh
  exact hP3B η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    k_self φ_F hφF_cd hφF_inv hδs0 hδs_lt hφF_ball hΦ_sheetF hF_strip_clean
    hG_arc_off_B hCol_clear_foreignMB hf₂_c hf₂_b hf₂_d hf₂_sh

/-- **`Sub3.2` V3 Reduction with Pass 1 + Pass 2A (`GA`) Unconditionally Closed (`sub32V3_of_P1_P3B`, `k = 2`)**. -/
theorem sub32V3_of_P1_P3B
    (hP1 : Sub32Piece1_OwnBaseProbeClear)
    (hP3B : Sub32Piece3B_Pass2BGBClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  r2b_sub32V3_of_P1_P3 hP1 (sub32_pass2_of_pass2B_GB hP3B)

/-- **Master `F3-Sub3` V3 Reduction with Pass 1 + Pass 2A (`GA`) Unconditionally Closed (`sub3V3_of_P1_P3B`, `k = 2`)**. -/
theorem sub3V3_of_P1_P3B
    (hP1 : Sub32Piece1_OwnBaseProbeClear)
    (hP3B : Sub32Piece3B_Pass2BGBClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  r2b_sub3V3_of_P1_P3 hP1 (sub32_pass2_of_pass2B_GB hP3B)

/-- **Ready-To-Use `GB` Vertical-Corridor Cap Data in the `(9/20) * R` Shell (`sub32_nearGB_corridor_data`)**:
Direct 1-call wrapper around `BdyV2_06A.bdyV2_stage2_GB_all_corridor_data_str` with EVERY shell,
local-finiteness, and `v0Stage4Obs_noCapBdy`-avoidance hypothesis discharged for any near `GB`
branch `(l, j)` meeting `{dist (r p₀) (r y) < (11/100) * R}`! -/
theorem sub32_nearGB_corridor_data
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B)
    (hSph_capBdy : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hNear : ((S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}
    let K_bad : Set M := v0Stage4Obs_noCapBdy Qv ∪
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_sh ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W3.toV2.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * R}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let K_forS1 : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ l), (S1.T m).stage.toThickened.thickening
  have hKforS1_cl : IsClosed K_forS1 :=
    ((sub32_s1_lf Qv hLift S1 S2_r1).subset fun m => Set.iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun _ => (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  let K_ext : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_forS1
  have hKext_cl : IsClosed K_ext := (v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKforS1_cl
  rcases hNear with ⟨y₁, hy₁B, hy₁Sh⟩
  have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
    Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen l j' true (by simpa using hy₁B) hy₁Sh
  have hRaw := bdyV2_stage2_GB_all_corridor_data_str Qv hLift hCorner_pw ownProbe S1 hS1_own
    hKind hExt S2_r1 (sub32_widen_W3_to_chain2 W3) S'.toV0SecondSphereFamilyGen hSph_capBdy (sub32_s2_lf Qv hLift S1 S2_r1)
    l j hKext_cl hUsh_open
    ((sub32_sphere_avoid_v0Obs_noCapBdy Qv hLift S1 S2_r1 S'.toV0SecondSphereFamilyGen l).union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        sub32_sphere_avoid_foreign_S1 Qv hLift S1 S2_r1 S' l m hml))
    (fun y hy => (h920.2.2 y hy).trans (by linarith))
    (fun u hu hret v hmem => hmem.elim
      (sub32_stage1_openBase_avoid_v0Obs_noCapBdy_noOwnNeck Qv hLift S1 S2_r1 W3.toV2 l hu hret v)
      fun hfor => by
        rcases Set.mem_iUnion.mp hfor with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hm with ⟨hml, hym⟩
        have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]; left
          exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m' => (hret m').le, rfl⟩, rfl⟩
        exact (Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hml)) hy_S1 hym).elim)
    ((sub32_stage1_torus_avoid_v0Obs_noCapBdy Qv hLift S1 hTorNS l j).union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        (S1.stage1_pw (Ne.symm hml)).mono_left fun y hy => by
          dsimp only; rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)))
    (fun y hy => (h920.2.1 y hy).trans (by linarith))
    ((sub32_GB_avoid_v0Obs_noCapBdy Qv hLift S1 S2_r1 W3.toV2 l j').union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        S2_r1.branchBodyDisjointForeignStage1 l m (Ne.symm hml) (Sum.inr j')))
    (fun y hy => (h920.1 y (by simpa using hy)).trans (by linarith))
  have hSub_bad : v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
        ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
          (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier := by
    rintro y ((hobs | hs1) | hs2)
    · exact Or.inl (Or.inl (Or.inl hobs))
    · rcases Set.mem_iUnion.mp hs1 with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hml, hm⟩⟩)))
    · exact Or.inr hs2
  refine ⟨fun u₀ hu₀ hret => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hθφ => ?_⟩
  · obtain ⟨rm, hrm0, hD⟩ := hRaw.1 u₀ hu₀ hret
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hD r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hSub_bad, hsh, hMB, hbB, harc⟩⟩
  · obtain ⟨rm, hrm0, hD⟩ := hRaw.2.1 j₂ e_rad
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hD r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hSub_bad, hsh, hMB, hbB, harc⟩⟩
  · obtain ⟨rm, hrm0, hD⟩ := hRaw.2.2 j₂ θ₀ φ₀ hθφ
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hD r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hSub_bad, hsh, hMB, hbB, harc⟩⟩

end Pass2BReduction

#print axioms sub32_stepC_pass2A_clear_GA_nobB
#print axioms sub32_pass2_of_pass2B_GB
#print axioms sub32V3_of_P1_P3B
#print axioms sub3V3_of_P1_P3B
#print axioms sub32_nearGB_corridor_data

end Poincare4DModern.Core
