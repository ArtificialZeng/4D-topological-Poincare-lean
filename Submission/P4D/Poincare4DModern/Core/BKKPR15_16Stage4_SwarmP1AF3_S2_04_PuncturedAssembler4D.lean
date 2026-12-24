import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_03_RepairedGuideRoute4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub2 — Module 04: Obstruction-9B/9C/9D-Free Punctured Envelope Assembler
(`BKKPR15_16Stage4_SwarmP1AF3_S2_04_PuncturedAssembler4D`)

Unconditionally discharges **Sublemma 3 (`F3S2Sub3_PuncturedEnvelopeAssembler`)** from `01_Skeleton4D`
without hitting Obstructions 9B, 9C, or 9D:

1. **Closed Augmented External + Exact-Neck/Slab Obstacle (`isClosed_f3s2ExtAndExactObstacle`)**:
   Proves `f3s2ExtAndExactObstacle S1 k := v5cStage1ExtObstacle S1 k ∪ ⋃ m,
   swarmRound2ModelExactNeckAndSlab Qv m` is closed (`IsClosed`), allowing the 3-phase locally-finite
   assembler (`SwarmV5Close.swarmV5Close_assemble_wideShell_general`) to enforce **post-puncture**
   exact neck-and-slab clearance directly on every assembled `bodyEnv` (eliminating Obstruction 9D's
   unpunctured `coarseBodyEnv` trap!).
2. **General Exact-Clear Branch-Resolution Assembler (`f3s2_assemble_branchResolution_exactClear`)**:
   Converts ANY `sp : F3S2GlobalBranchSpec (η_branch := η_branch) S1` into a literal
   `R : SwarmV5.SwarmOblig2BBranchResolution S1 η_branch` whose actual post-puncture `bodyEnv` and
   `openCapsEnv` for every `.parallelTorus` branch avoid every
   `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`.
3. **Unconditional Discharge of Sublemma 3 (`f3s2_sub3_puncturedEnvelopeAssembler`)**:
   Specializes to `SwarmV5.swarmGuidePieceRadius η_fill` at native `stage4TwoRoundEta_v4 η_fill`.
4. **One-Shot Spec-to-Handoff Closer (`f3s2_round1Stage2Output_of_globalBranchSpec`)**:
   Directly upgrades any `F3S2GlobalBranchSpec S1` + `SwarmV5.SwarmOblig2BStage1KindClear S1` into
   literal `F3S2Round1Stage2Output S1 (SwarmV5.swarmGuidePieceRadius η_fill)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PuncturedAssembler

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The augmented Stage-1 external + fixed Round-2 exact neck-and-slab obstacle
`f3s2ExtAndExactObstacle S1 k` is closed. -/
theorem isClosed_f3s2ExtAndExactObstacle
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    IsClosed (f3s2ExtAndExactObstacle S1 k) :=
  (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 k).union
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1

/-- **Obstruction-9B/9C/9D-Free Global Branch-Resolution Assembler
(`f3s2_assemble_branchResolution_exactClear`)**:
Runs `SwarmV5Close.swarmV5Close_assemble_wideShell_general` over `f3s2ExtAndExactObstacle S1`
and packages the output into a literal `SwarmV5.SwarmOblig2BBranchResolution S1 η_branch` whose
post-puncture `bodyEnv ∪ openCapsEnv` for every `.parallelTorus` branch avoids every fixed
`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`. -/
theorem f3s2_assemble_branchResolution_exactClear
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : F3S2GlobalBranchSpec (η_branch := η_branch) S1) :
    ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 η_branch,
      R.hG_eq = sp.wideSpec.hG_eq ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
          (h : S1.isParTorus k (j.cast (sp.wideSpec.hG_eq k))),
        (R.branchA k j h).bodyEnv ⊆ (sp.wideSpec.choiceA k j h).coarseBodyEnv ∧
        (R.branchA k j h).openCapsEnv ⊆ (sp.wideSpec.choiceA k j h).openCapsEnv ∧
        (R.branchB k j h).bodyEnv ⊆ (sp.wideSpec.choiceB k j h).coarseBodyEnv ∧
        (R.branchB k j h).openCapsEnv ⊆ (sp.wideSpec.choiceB k j h).openCapsEnv) ∧
      (∀ (m k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
          (h : S1.isParTorus k (j.cast (R.hG_eq k))),
        Disjoint ((R.branchA k j h).bodyEnv ∪ (R.branchA k j h).openCapsEnv)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∧
        Disjoint ((R.branchB k j h).bodyEnv ∪ (R.branchB k j h).openCapsEnv)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) := by
  obtain ⟨branchA, branchB, hPw, hA, hB⟩ :=
    SwarmV5Close.swarmV5Close_assemble_wideShell_general sp.wideSpec
  have hExt_sub (k : Qv.Q.S.κ) :
      SwarmV5Close.v5cStage1ExtObstacle S1 k ⊆ f3s2ExtAndExactObstacle S1 k :=
    subset_union_left
  have hExact_sub (m k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ f3s2ExtAndExactObstacle S1 k :=
    (subset_iUnion (fun l => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) m).trans
      subset_union_right
  refine ⟨{
    hG_eq := sp.wideSpec.hG_eq
    branchA := branchA
    branchB := branchB
    parBodies_pw := fun x y hxy => by
      have h := hPw hxy
      rcases x with ⟨_, ⟨_ | _, _⟩⟩ <;> rcases y with ⟨_, ⟨_ | _, _⟩⟩ <;> exact h
    parBody_disj_foreign_stage1 := fun k l hkl j h =>
      ⟨(hA k j h).1.mono_right
          ((SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hkl).trans (hExt_sub k)),
       (hB k j h).1.mono_right
          ((SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hkl).trans (hExt_sub k))⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ =>
      SwarmV5Close.v5cStage1ExtObstacle_localFill_disj S1 k₁ k₂ j₂
        (Disjoint.union_left
          ((hA k₁ j₁ h₁).1.mono_right (hExt_sub k₁))
          ((sp.openClear.hOpen_Zext k₁ j₁ h₁).1.mono (hA k₁ j₁ h₁).2.2.1 (hExt_sub k₁)))
        (Disjoint.union_left
          ((hB k₁ j₁ h₁).1.mono_right (hExt_sub k₁))
          ((sp.openClear.hOpen_Zext k₁ j₁ h₁).2.mono (hB k₁ j₁ h₁).2.2.1 (hExt_sub k₁)))
    parOpenCaps_disj_stage1 := fun k l j h =>
      ⟨(sp.openClear.hOpen_S1 k l j h).1.mono_left (hA k j h).2.2.1,
       (sp.openClear.hOpen_S1 k l j h).2.mono_left (hB k j h).2.2.1⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩
      · have hne : (⟨k₁, a⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨k₂, b⟩ := by
          intro hEq; apply hxy
          cases hEq; rfl
        exact ((sp.openClear.hOpen_other k₁ a h₁ k₂ b h₂).2.2 hne).1.mono
          (hA k₁ a h₁).2.2.1 (hA k₂ b h₂).2.1
      · exact (sp.openClear.hOpen_other k₁ a h₁ k₂ b h₂).1.mono
          (hA k₁ a h₁).2.2.1 (hB k₂ b h₂).2.1
      · exact (sp.openClear.hOpen_other k₁ a h₁ k₂ b h₂).2.1.mono
          (hB k₁ a h₁).2.2.1 (hA k₂ b h₂).2.1
      · have hne : (⟨k₁, a⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨k₂, b⟩ := by
          intro hEq; apply hxy
          cases hEq; rfl
        exact ((sp.openClear.hOpen_other k₁ a h₁ k₂ b h₂).2.2 hne).2.mono
          (hB k₁ a h₁).2.2.1 (hB k₂ b h₂).2.1
    parOwnCollar := fun k j h =>
      ⟨Disjoint.union_left
          ((hA k j h).1.mono_right
            ((SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 k).trans (hExt_sub k)))
          ((sp.openClear.hOpen_Zext k j h).1.mono (hA k j h).2.2.1
            ((SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 k).trans (hExt_sub k))),
       Disjoint.union_left
          ((hB k j h).1.mono_right
            ((SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 k).trans (hExt_sub k)))
          ((sp.openClear.hOpen_Zext k j h).2.mono (hB k j h).2.2.1
            ((SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 k).trans (hExt_sub k)))⟩
    parForeignCollar := fun k l hkl j h =>
      ⟨Disjoint.union_left
          ((hA k j h).1.mono_right
            ((SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hkl).trans (hExt_sub k)))
          ((sp.openClear.hOpen_Zext k j h).1.mono (hA k j h).2.2.1
            ((SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hkl).trans (hExt_sub k))),
       Disjoint.union_left
          ((hB k j h).1.mono_right
            ((SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hkl).trans (hExt_sub k)))
          ((sp.openClear.hOpen_Zext k j h).2.mono (hB k j h).2.2.1
            ((SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hkl).trans (hExt_sub k)))⟩
    parSmall := fun k j h => ⟨(hA k j h).2.2.2, (hB k j h).2.2.2⟩ },
    rfl,
    fun k j h => ⟨(hA k j h).2.1, (hA k j h).2.2.1, (hB k j h).2.1, (hB k j h).2.2.1⟩,
    fun m k j h =>
      ⟨Disjoint.union_left
          ((hA k j h).1.mono_right (hExact_sub m k))
          ((sp.openClear.hOpen_Zext k j h).1.mono (hA k j h).2.2.1 (hExact_sub m k)),
       Disjoint.union_left
          ((hB k j h).1.mono_right (hExact_sub m k))
          ((sp.openClear.hOpen_Zext k j h).2.mono (hB k j h).2.2.1 (hExact_sub m k))⟩⟩

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA 3 (`f3s2_sub3_puncturedEnvelopeAssembler`)**:
Proves `F3S2Sub3_PuncturedEnvelopeAssembler` unconditionally at native `stage4TwoRoundEta_v4 η_fill`. -/
theorem f3s2_sub3_puncturedEnvelopeAssembler : F3S2Sub3_PuncturedEnvelopeAssembler := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift S1 sp
  obtain ⟨R, _, _, hExact⟩ := f3s2_assemble_branchResolution_exactClear sp
  exact ⟨R, hExact⟩

/-- **One-Shot Spec-to-Handoff Closer (`f3s2_round1Stage2Output_of_globalBranchSpec`)**:
Directly converts any `sp : F3S2GlobalBranchSpec (η_branch := SwarmV5.swarmGuidePieceRadius η_fill) S1`
and `SwarmV5.SwarmOblig2BStage1KindClear S1` into literal `F3S2Round1Stage2Output S1
(SwarmV5.swarmGuidePieceRadius η_fill)`! -/
theorem f3s2_round1Stage2Output_of_globalBranchSpec
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hKindClear : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (sp : F3S2GlobalBranchSpec (η_branch := SwarmV5.swarmGuidePieceRadius η_fill) S1) :
    Nonempty (F3S2Round1Stage2Output S1 (SwarmV5.swarmGuidePieceRadius η_fill)) := by
  obtain ⟨R, hExact⟩ := f3s2_sub3_puncturedEnvelopeAssembler sp
  exact f3s2_sub5_round1BranchHandoffAssembly hKindClear R hExact

end PuncturedAssembler

#print axioms f3s2_sub3_puncturedEnvelopeAssembler
#print axioms f3s2_round1Stage2Output_of_globalBranchSpec

end Poincare4DModern.Core
