import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D

/-!
# CaseASep Master Closure: B-Side Core-Injective Generic Family `G` & Exact Obstructions (`CaseASep_CloseBGeneric4D`)

Unifies the four `CaseASep_*` modules into end-to-end bridges to `CdxUltra25_23`
(`cdxUltra25_round1_of_selected_caseA`), `CdxUltra25_27`, and `CdxUltra25_28`
(`cdxUltra25_widePlan_of_initial_B_cores`), together with the exact 4D topological obstructions for
arbitrary fixed `sep`:

## Positive Results (Eliminating All Case-B Shells)
1. **Unconditional Outer-Collar Separation (`CaseASep_01`)**: For ANY `sep`, initial B-side caps
   are unconditionally collectively injective on `{1/2 ≤ ‖u‖}`. Thus full B-core injectivity reduces
   to `{‖u‖ < 1/2}` (`caseASep_round1_of_inner_B_cores_and_caseA_build`).
2. **Constructive `sep.C_parB` Replacement from Clean `sep.M_B1` (`CaseASep_02` + `03A` + `03B`)**:
   Because `V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1` does not depend on `sep`, thinning clean
   `sep.M_B1` via `thinHalfCollar_v5` and replacing `sep.C_parB` by its parallel subcaps constructs
   a literal `sep'` with globally collectively injective B-cores — with **ZERO** hypotheses on
   original `sep.C_parB` — delivering:
   - `caseASep_round1_of_clean_MB1_and_caseA_build` (direct reduction to literal `V0Round1WitnessV3`),
   - `caseASep_widePlan_of_clean_MB1` (delivers `sep'`, B-core-injective `G`, Case-A-only `Sel`,
     and `Nonempty (CdxUltra25WideGlobalPlan Sel V ρ_B)` via `CdxUltra25_28`),
   - `caseASep_round1_of_orig_M1_clean_and_caseA_build` (automatic inner-to-outer clearance when
     `sep.M_A1 = outCaps.toF3S2.clean.capA`, `sep.M_B1 = outCaps.toF3S2.clean.capB`).

## Exact Obstructions for Arbitrary Fixed `sep` (`CaseASep_04`)
3. Because `Extra05EGenericCapFamily` confines `Set.range (G.C x).disc.framing ⊆ Set.range (C₀ x).disc.framing`
   (`G.sub`), and frozen `Extra05Round1SeparatedCapsV2` imposes no inner-disk (`‖u‖ < 1/2`)
   injectivity or pairwise disjointness on `sep.C_parB` (nor on immersed `sep.M_B1`), BOTH
   essential B-B crossing slabs (`CaseASepBBCrossingSlabCert`) and single-cap balanced 2-kink
   self-plumbings (`CaseASepSelfPlumbingCert`) prevent ANY B-core-injective `G` over fixed `sep`
   (`caseASep_fixed_sep_obstructions_summary`), witnessed non-vacuously in `Euc4`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section MasterBridges

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Inner-Half B-Core Bridge to Literal `V0Round1WitnessV3`**:
Because outer-collar (`1/2 ≤ ‖u‖`) B-core collective injectivity is unconditional (`CaseASep_01`),
inner-half (`‖u‖ < 1/2`) collective injectivity + inner-to-outer avoidance suffices for a Case-A-only
`V0Round1WitnessV3` via `CdxUltra25_23.cdxUltra25_round1_of_selected_caseA`. -/
theorem caseASep_round1_of_inner_B_cores_and_caseA_build
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hIn : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (hIO : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
      (extra05E_sub25_initCap sep x).disc.core u ≠
        (extra05E_sub25_initCap sep y).disc.core v)
    (hBuild : ∀ (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
      (Sel : Extra05EPunctureSelection G),
      (∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false) →
      ∃ Body : Extra05ESub25BodyData G,
        Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (Extra05ESub25ChildBData Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨G, hB, _, _⟩ := caseASep_exists_B_core_inj_generic_of_inner_B_cores hFull hIn hIO
  exact cdxUltra25_round1_of_selected_caseA probe hClear G hB (hBuild G)

/-- **Clean-`sep.M_B1` Bridge to Literal `V0Round1WitnessV3` (Zero Hypotheses on `sep.C_parB`)**:
Replaces `sep.C_parB` via `thinHalfCollar_v5` push-off from clean `sep.M_B1`, builds a B-core-injective
`G` over `sep'`, and invokes `CdxUltra25_23.cdxUltra25_round1_of_selected_caseA` — eliminating all
Case-B shells for literal frozen `V0Round1WitnessV3`. -/
theorem caseASep_round1_of_clean_MB1_and_caseA_build
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1 : ∀ k m,
      Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core))
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hBuild : ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
        (extra05E_sub25_initCap sep') P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'))
      (Sel : Extra05EPunctureSelection G),
      (∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false) →
      ∃ Body : Extra05ESub25BodyData G,
        Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (Extra05ESub25ChildBData Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨sep', G, hB, _, _⟩ := caseASep_exists_B_core_inj_generic_of_clean_MB1 sep hFull hClear.1
    hMB1_inj hMB1_disj_MA1 hMB1_inner_outerB hMA1_inner_outerB
  exact cdxUltra25_round1_of_selected_caseA probe hClear G hB (hBuild sep' G)

/-- **Matched Concrete Wide Case-A Plan from Clean `sep.M_B1`**:
Directly delivers `sep'`, B-core-injective `G`, Case-A-only `Sel`, Voronoi data `V`, and a
`CdxUltra25WideGlobalPlan Sel V ρ_B` via `CaseASep_03B` + `CdxUltra25_28`. -/
theorem caseASep_widePlan_of_clean_MB1
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1 : ∀ k m,
      Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core))
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      ∃ G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep'.hG_eq))
          (s2bInitCap sep') P.orient (s2bZopen Qv S1) (s2bZcore sep'),
        (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
          (G.C x).disc.core u = (G.C y).disc.core v → (x, u) = (y, v)) ∧
        ∃ Sel : Extra05EPunctureSelection G,
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
          ∃ (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
            (ρ_B : Qv.Q.S.κ → ℝ), Nonempty (CdxUltra25WideGlobalPlan Sel V ρ_B) := by
  obtain ⟨sep', _, hB_core⟩ := caseASep_exists_embedded_B_sep_of_clean_MB1 sep hFull hClear.1
    hMB1_inj hMB1_disj_MA1 hMB1_inner_outerB hMA1_inner_outerB
  obtain ⟨G, Sel, hA, V, ρ_B, hPlan⟩ := cdxUltra25_widePlan_of_initial_B_cores hFull probe hClear hB_core
  have hB_G : ∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      (G.C x).disc.core u = (G.C y).disc.core v → (x, u) = (y, v) :=
    (cdxUltra25_sub25_caseA_targets_iff G).mp ⟨Sel, fun x u => hA ⟨x, u⟩⟩
  exact ⟨sep', G, hB_G, Sel, hA, V, ρ_B, hPlan⟩

/-- Specialization of `caseASep_round1_of_clean_MB1_and_caseA_build` when `sep.M_A1` and `sep.M_B1`
are the original outward caps `outCaps.toF3S2.clean.capA/capB`. -/
theorem caseASep_round1_of_orig_M1_clean_and_caseA_build
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hMA1_eq : sep.M_A1 = outCaps.toF3S2.clean.capA)
    (hMB1_eq : sep.M_B1 = outCaps.toF3S2.clean.capB)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1 : ∀ k m,
      Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core))
    (hBuild : ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
        (extra05E_sub25_initCap sep') P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'))
      (Sel : Extra05EPunctureSelection G),
      (∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false) →
      ∃ Body : Extra05ESub25BodyData G,
        Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (Extra05ESub25ChildBData Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨sep', G, hB, _, _⟩ := caseASep_exists_B_core_inj_generic_of_orig_M1_clean sep hFull
    hClear.1 hMA1_eq hMB1_eq hMB1_inj hMB1_disj_MA1
  exact cdxUltra25_round1_of_selected_caseA probe hClear G hB (hBuild sep' G)

/-- **Combined Exact Fixed-`sep` Obstruction Summary**:
Certifies why arbitrary fixed `sep` (`G.sub`-confined) cannot unconditionally yield a B-core-injective
`G` without leaving `Set.range (extra05E_sub25_initCap sep x).disc.framing` (as `CaseASep_03B` does
when `sep.M_B1` is clean): both two-cap B-B crossing slabs and single-cap self-plumbings block EVERY
`G` over fixed `sep`, and the local smooth crossing-slab obstruction is non-vacuous in `Euc4`. -/
theorem caseASep_fixed_sep_obstructions_summary
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (orientEuc4 : SmoothOrientation4D Euc4) :
    (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
      x ≠ y → x.2.1.isRight = true → y.2.1.isRight = true →
      CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y →
      ∀ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (extra05E_sub25_initCap sep) P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
        ¬ ∃ Sel : Extra05EPunctureSelection G,
          ∀ z (u : Sel.P z), (Sel.partner z u).1.2.1.isRight = false) ∧
    (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
      x.2.1.isRight = true →
      CaseASepSelfPlumbingCert (extra05E_sub25_initCap sep x) →
      ∀ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (extra05E_sub25_initCap sep) P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
        ¬ ∃ Sel : Extra05EPunctureSelection G,
          ∀ z (u : Sel.P z), (Sel.partner z u).1.2.1.isRight = false) ∧
    (∃ (b : Bool → FramedDiskBoundary Euc4 ∅)
      (C₀ : ∀ i : Bool, SmoothCap4D (b i))
      (C_sep : SmoothCap4D (b false)),
      let Z_open : Set Euc4 := Set.range (b false).map ∪ Set.range (b true).map
      Nonempty (Extra05EGenericCapFamily b C₀ orientEuc4 Z_open (fun _ => ∅)) ∧
      (∀ G : Extra05EGenericCapFamily b C₀ orientEuc4 Z_open (fun _ => ∅),
        ∃ u v : ClosedD2, (G.C false).disc.core u = (G.C true).disc.core v) ∧
      Disjoint (Set.range C_sep.disc.framing) (Set.range (C₀ true).disc.framing)) :=
  ⟨fun _ _ hne hx hy H G => (caseASep_no_caseA_only_of_crossingSlab hne hx hy H G).2,
   fun _ hx H G => (caseASep_no_caseA_only_of_selfPlumbing hx H G).2,
   caseASep_local_crossing_B_pair_obstruction orientEuc4⟩

end MasterBridges

#print axioms caseASep_round1_of_inner_B_cores_and_caseA_build
#print axioms caseASep_round1_of_clean_MB1_and_caseA_build
#print axioms caseASep_widePlan_of_clean_MB1
#print axioms caseASep_round1_of_orig_M1_clean_and_caseA_build
#print axioms caseASep_fixed_sep_obstructions_summary

end Poincare4DModern.Core
