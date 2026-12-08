/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_06_ProtectedParallelUpstreamAndBudgetedEnds4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D

/-!
# Frontier #3 `ChildA` Positive-Genus Lead — Module 07: Zero-Hypothesis Literal `Extra05Round1SeparatedCapsV2` & Derived `p : S2BPuncIdx Sel` on `a4WitnessDETInput`
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_07_ZeroHypLiteralSepAndDerivedPuncture4D`)

Combines:
- `ChildALead_06.childALead_06_concrete_protected_normalized_whitney_hit` (zero-hypothesis
  normalized protected Stage-3 witness with `Sub24ProtStage3Extra` + `Subsingleton κ` + genuine
  Whitney-core self-collision on `a4WitnessDETInput`), and
- `Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep` (unconditional Slot-1 closure producing
  literal `Extra05Round1SeparatedCapsV2` without any `∨ guard_hit` disjunction or `NoPar` weakening!)

to deliver with **ZERO HYPOTHESES AT ALL** on concrete `a4WitnessDETInput`:

1. `childALead_07_zeroHyp_a4_actual_parallelTorus_literal_sep_and_derived_puncture`:
   - `Subsingleton Qv_n.Q.S.κ` and literal `Sub24ProtStage3Extra`,
   - actual Whitney-core self-collision `u' ≠ v' ∧ (Qv_n.Q.S.whitney k).core u' = (Qv_n.Q.S.whitney k).core v'`,
   - actual `.parallelTorus` branch `S1.isParTorus k j₀` and `0 < (S1.T k).stage.toThickened.genus`,
   - literal `V0Stage1ClearV3_ClosedLoc`, `Sub24ProtStage1HalfwayNeck`, and **literal full**
     `sep : Extra05Round1SeparatedCapsV2 η_fill Qv_n hLift_n oc S1` (ZERO `∨ guard_hit`, ZERO `NoPar`!),
   - explicit A-branch `x_A : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq` (`x_A.2.1.isRight = false`)
     with **real nonempty** `(s2bZcore sep x_A).Nonempty`,
   - **genuinely derived** `(H_A, Sel_A, p : S2BPuncIdx Sel_A)` with `p.1 = x_A` (ZERO postulated `p`,
     ZERO `hB`, ZERO `hCaseA`!), AND
   - on the exact same `sep`, a legal generic family `H_B` whose every selection retains a B-partner
     (confirming the exact logical necessity of `hB` / `V0D03` for all-Case-A consumers).

2. `childALead_07_zeroHyp_a4_literal_sep_ready_for_cdx25p1_52_and_cdx25B_96`:
   Packages the exact same zero-hypothesis `(Qv_n, hLift_n, oc, probe, ε, S1, sep, k, j₀)` on
   `a4WitnessDETInput` together with the direct firing hooks: ANY B–B-hit-free generic family `G` on
   `sep` (equivalently any all-Case-A `(G, Sel, hCaseA)`) and ANY positive seam budget `C > 0`
   immediately derive `(G', Sel', p)` (`p.1.2.1.isRight = false`, `(s2bZcore sep p.1).Nonempty`) and
   fire BOTH `Cdx25P1_52.cdx25p1_positive_actual_childA_and_meridian_endpoints` AND
   `Cdx25B_96.cdx25B_positive_actual_childA_budgeted_childB_ends` on that identical `D`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ZeroHypLiteralSepPositiveGenus

/-- **ZERO-HYPOTHESIS Concrete `a4WitnessDETInput` → Actual `.parallelTorus` → Literal Full
`Extra05Round1SeparatedCapsV2` → Derived `p : S2BPuncIdx Sel` under Real Nonempty `s2bZcore sep`**:
No `∨ guard_hit`, no `NoPar`, no `hB`, no `hCaseA`, no postulated `p`, no thin-dual special case. -/
theorem childALead_07_zeroHyp_a4_actual_parallelTorus_literal_sep_and_derived_puncture :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv_n : P1APreparedStage3Output_v5 η P)
      (hLift_n : SwarmCliffordModelLiftEq_v5 Qv_n)
      (oc : Sub24OutwardCaps Qv_n hLift_n)
      (probe : Sub24ForeignBaseProbe Qv_n hLift_n)
      (ε : SwarmV5.SwarmV4CapLabel Qv_n → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv_n hLift_n)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv_n hLift_n oc S1)
      (k : Qv_n.Q.S.κ) (j₀ : Fin (S1.C k).g)
      (x_A : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (H_A : Cdx25p1CorridorGenericFamily sep)
      (Sel_A : Extra05EPunctureSelection H_A)
      (p : S2BPuncIdx Sel_A),
      Subsingleton Qv_n.Q.S.κ ∧
      Sub24ProtStage3Extra η P Qv_n hLift_n ∧
      (∃ u' v' : ClosedD2, u' ≠ v' ∧
        (Qv_n.Q.S.whitney k).core u' = (Qv_n.Q.S.whitney k).core v') ∧
      S1.isParTorus k j₀ ∧
      0 < (S1.T k).stage.toThickened.genus ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      (∀ l, ε ⟨l, extra05_capAIdx Qv_n l⟩ ≤ oc.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv_n) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv_n hLift_n S1 ∧
      x_A.1 = k ∧
      x_A.2.1.isRight = false ∧
      (s2bZcore sep x_A).Nonempty ∧
      p.1 = x_A ∧
      (∃ (x_B : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        (H_B : Cdx25p1CorridorGenericFamily sep) (u v : ClosedD2),
        x_B.1 = k ∧ x_B.2.1.isRight = true ∧
        u ≠ v ∧ (H_B.C x_B).disc.core u = (H_B.C x_B).disc.core v ∧
        ∀ Sel_B : Extra05EPunctureSelection H_B,
          CdxAstra25SelectedSelfPair Sel_B x_B u v ∧
          ¬ (∀ q : S2BPuncIdx Sel_B, (Sel_B.partner q.1 q.2).1.2.1.isRight = false)) := by
  intro η_fill η P
  obtain ⟨Qv_n, hLift_n, k, u', v', hSubsing, hProt_n, huv', hHit', _⟩ :=
    childALead_06_concrete_protected_normalized_whitney_hit η
  obtain ⟨oc, probe, ε, hε_bounds, hεA, S1, hClearV3_CL, hHalfway, ⟨sep⟩⟩ :=
    sub24Prot_exists_monotone_S1_and_sep η_fill Qv_n hLift_n hProt_n
  obtain ⟨i₁, i₂, _, _, hPar⟩ :=
    cdxUltra25_positiveJoint_stage1_collision_forces_parallel
      S1 (k := k) (l := k) (u := u') (v := v') (fun h => huv' (congrArg Prod.snd h)) hHit'
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (S1.C k).g, S1.isParTorus k j₀ := by
    rcases hPar with h1 | h2
    · exact ⟨i₁, h1⟩
    · exact ⟨i₂, h2⟩
  obtain ⟨hg, _⟩ := S1.stage1_basis_props k
  have hpos : 0 < (S1.T k).stage.toThickened.genus := by
    rw [hg]; exact (S1.C k).hg
  let j' : Fin (S1.T k).stage.toThickened.genus := j₀.cast (sep.hG_eq k).symm
  have hpar' : S1.isParTorus k (j'.cast (sep.hG_eq k)) := by simpa [j'] using hj₀
  let x_A : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inl j', hpar'⟩⟩
  let x_B : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inr j', hpar'⟩⟩
  obtain ⟨hObs_ne, ⟨H_A, Sel_A, p, hp_eq⟩, ⟨H_B, uB, vB, huB_ne, huB_eq, hB_obst⟩⟩ :=
    childALead_06_sep_of_actual_parallelTorus_gives_derived_A_puncture_and_forced_B_obstruction
      Qv_n hLift_n hProt_n.toFull oc S1 sep hj₀
  exact ⟨Qv_n, hLift_n, oc, probe, ε, S1, sep, k, j₀, x_A, H_A, Sel_A, p,
    hSubsing, hProt_n, ⟨u', v', huv', hHit'⟩, hj₀, hpos, hε_bounds, hεA, hClearV3_CL, hHalfway,
    rfl, rfl, hObs_ne, hp_eq,
    ⟨x_B, H_B, uB, vB, rfl, rfl, huB_ne, huB_eq, hB_obst⟩⟩

/-- **ZERO-HYPOTHESIS Concrete `a4WitnessDETInput` Protected Literal-`sep` Package Ready for
`Cdx25P1_52` + `Cdx25B_96`**:
Supplies the zero-hypothesis `(Qv_n, hLift_n, oc, probe, ε, S1, sep, k, j₀)` on `a4WitnessDETInput`
with literal `sep : Extra05Round1SeparatedCapsV2`, actual `S1.isParTorus k j₀`, and `0 < genus`,
such that ANY B–B-hit-free generic family `G` on `sep` (the SOLE remaining assumption `hB` on this
general protected pipeline!) and ANY positive budget `C > 0` immediately derive a positive-genus
puncture `p : S2BPuncIdx Sel'` (`p.1.2.1.isRight = false`, `(s2bZcore sep p.1).Nonempty`) and fire
BOTH `Cdx25P1_52` AND `Cdx25B_96` on that identical `D`! -/
theorem childALead_07_zeroHyp_a4_literal_sep_ready_for_cdx25p1_52_and_cdx25B_96 :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv_n : P1APreparedStage3Output_v5 η P)
      (hLift_n : SwarmCliffordModelLiftEq_v5 Qv_n)
      (oc : Sub24OutwardCaps Qv_n hLift_n)
      (probe : Sub24ForeignBaseProbe Qv_n hLift_n)
      (ε : SwarmV5.SwarmV4CapLabel Qv_n → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv_n hLift_n)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv_n hLift_n oc S1)
      (k : Qv_n.Q.S.κ) (j₀ : Fin (S1.C k).g),
      Subsingleton Qv_n.Q.S.κ ∧
      Sub24ProtStage3Extra η P Qv_n hLift_n ∧
      S1.isParTorus k j₀ ∧
      0 < (S1.T k).stage.toThickened.genus ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv_n) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv_n hLift_n S1 ∧
      (∀ (G : Cdx25p1CorridorGenericFamily sep),
        (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (a b : ClosedD2),
          x.2.1.isRight = true → y.2.1.isRight = true → (x, a) ≠ (y, b) →
          (G.C x).disc.core a ≠ (G.C y).disc.core b) →
        ∀ {C : ℝ}, 0 < C →
          ∃ (G' : Cdx25p1CorridorGenericFamily sep) (Sel' : Extra05EPunctureSelection G')
            (p : S2BPuncIdx Sel'),
            (∀ q : S2BPuncIdx Sel', (Sel'.partner q.1 q.2).1.2.1.isRight = false) ∧
            p.1.2.1.isRight = false ∧
            (s2bZcore sep p.1).Nonempty ∧
            ∃ (D : CdxUltra25SelectedWideBodyData Sel') (j_g : Fin (D.Body.branch p.1).genus)
              (CA : Extra05ESub25ChildAData D.Body),
              cdx25p1_selectedPunc D p.1 j_g = p ∧
              0 < (D.B.branch p.1).g ∧
              Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
              Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
              (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)) ∧
              let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1, j_g⟩
              ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv_n hLift_n S1 sep
                  (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1)
                (A : Cdx25B2RegularAnnulus Euc4) (d : ℝ) (E : Cdx25B2RegularAnnulus Euc4),
                Cdx25BActualBudgetedSeamReady D.B p.1 (D.f p.1 j_g) C Sph A ∧
                Cdx25BWideExitReady D.B p.1 (D.f p.1 j_g) Sph d ∧
                E.F = cdx25p1_nativeExit D i d ∧
                (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
                  cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D p.1 j_g)
                    (D.GN.glued (cdx25p1_selectedPunc D p.1 j_g)).sgnV1
                      (cdxUltra25_wideExitRawFramed d (1, q))) ∧
                (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  ((D.Body.branch p.1).bB j_g).map q) ∧
                Disjoint (E.F '' cdx25B_annulus) (cdx25p1_actualChildAFullUnion D CA) ∧
                Disjoint (E.F '' cdx25B_annulus) (A.F '' cdx25B_annulus)) := by
  intro η_fill η P
  obtain ⟨Qv_n, hLift_n, oc, probe, ε, S1, sep, k, j₀, _, _, _, _,
      hSubsing, hProt_n, _, hj₀, hpos, hε_bounds, hεA, hClearV3_CL, hHalfway, _, _, _, _, _⟩ :=
    childALead_07_zeroHyp_a4_actual_parallelTorus_literal_sep_and_derived_puncture
  refine ⟨Qv_n, hLift_n, oc, probe, ε, S1, sep, k, j₀,
    hSubsing, hProt_n, hj₀, hpos, hClearV3_CL, hHalfway, ?_⟩
  intro G hNoBB C hC
  exact childALead_06_kink_branchA_of_no_BB_hits_fires_cdx25B_96
    Qv_n hLift_n hProt_n.toFull oc probe hε_bounds hεA S1 hClearV3_CL sep hj₀ G hNoBB hC

end ZeroHypLiteralSepPositiveGenus

#print axioms Poincare4DModern.Core.childALead_07_zeroHyp_a4_actual_parallelTorus_literal_sep_and_derived_puncture
#print axioms Poincare4DModern.Core.childALead_07_zeroHyp_a4_literal_sep_ready_for_cdx25p1_52_and_cdx25B_96

end Poincare4DModern.Core
