import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B_CoveredCertAndPositiveAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08C_Prop162TransferAudit4D

/-!
# CaseASep Master Closure: B-Side Core-Injective Generic Family `G` & Exact Obstructions (`CaseASep_CloseBGeneric4D`)

Unifies all five `CaseASep_*` modules into end-to-end bridges to `CdxUltra25_23`
(`cdxUltra25_round1_of_selected_caseA`), `CdxUltra25_27`, `CdxUltra25_28`, guard-free direct-child
endpoints `CdxUltra25_45`/`46D` and `CdxUltra25B_03C`/`07`, together with the exact 4D topological
obstructions for arbitrary fixed `sep` and sharp converse obstructions for small-offset parallel
push-off from immersed `sep.M_B1`:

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

/-- **Master Sharp Push-Off Converse Summary**:
Certifies why BOTH `hMB1_inj` (for `k = l` and `k ≠ l`) AND `hMB1_disj_MA1` in `CaseASep_03B`
are strictly necessary for small-offset parallel push-off from `sep.M_B1`: any core collision of
`sep.M_B1` (with itself, another `sep.M_B1`, or `sep.M_A1`) is automatically interior and
transverse, forcing all sufficiently small-offset `(sep.M_B1 l).swarmParSubCap` push-offs to
inherit self-hits, pair-hits, or `sep.M_A1` collisions. -/
theorem caseASep_sharp_pushoff_converse_summary
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :
    (∀ l (u v : ClosedD2), u ≠ v → (sep.M_B1 l).disc.core u = (sep.M_B1 l).disc.core v →
      ∃ δ > 0, ∀ (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        |o| < δ → ∃ a b : ClosedD2, a ≠ b ∧
          ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core a =
            ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core b) ∧
    (∀ k l (u v : ClosedD2), (k, u) ≠ (l, v) →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v →
      ∃ δ > 0, ∀ (s₁ s₂ : Bool) {o₁ o₂ ρ₁ ρ₂ : ℝ}
        (ho₁ : |o₁| ≤ 1 / 2) (ho₂ : |o₂| ≤ 1 / 2)
        (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 32) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32),
        |o₁| < δ → |o₂| < δ → ∃ a b : ClosedD2,
          ((sep.M_B1 k).swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.core a =
            ((sep.M_B1 l).swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.core b) ∧
    (∀ k l (u v : ClosedD2), (sep.M_A1 k).disc.core u = (sep.M_B1 l).disc.core v →
      ∃ δ > 0, ∀ (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        |o| < δ → ∃ a b : ClosedD2,
          (sep.M_A1 k).disc.core a = ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core b) :=
  ⟨caseASep_MB1_selfHit_forces_small_parSubCap_selfHit sep,
   caseASep_MB1_pairHit_forces_small_parSubCap_pairHit sep,
   caseASep_MA1_MB1_hit_forces_small_parSubCap_hit_MA1 sep⟩

/-- **Master Slot #2 Attacker Summary (`CLAUDE_LEAD_MSG_27 §3.2` & `MSG_28`)**:
Unifies the exact simultaneous 3-factory compatibility equivalence across all `Spec`, the Catch-22
refutation of all-Case-A concrete `Sub25SealConcreteBodyFactory` specs, and the live `Frontier_Swarm_V14`
Slot 4 vacuity defect (`caseASep_v14_slot4_vacuously_true`, NOT a geometric `ChildB` closure!). -/
theorem caseASep_factory_and_v14_audit_summary :
    ((∃ Spec : Sub25SealBodySpecFamily,
        Sub25SealConcreteBodyFactory Spec ∧
        Sub25SealConcreteChildAFactory Spec ∧
        Sub25SealConcreteChildBFactory Spec) ↔ Cdx25BJointBodyCapsFactory) ∧
    V0D03SelectedCaseAChildBOnWideBody :=
  ⟨caseASep_exists_compatible_spec_iff_jointFactory, caseASep_v14_slot4_vacuously_true⟩

/-- **Master `Frontier_Swarm_V15` & GPT Single-Hypothesis Audit Summary (`CaseASep_07A` + `07`)**:
1. Every `CdxUltra25WideGlobalPlanGen` unconditionally forces all punctures to be Case-A
   (`caseASep_wideGlobalPlan_forces_all_caseA`), so GPT's `CdxUltra25BNoPuncturesOrCoreEntry sep`
   unconditionally implies `CdxUltra25BSelectedCaseA sep` (geometrically realizing `μ(C_parB) = 0`
   in `M \ Z_open`, strictly stronger than BKKPR Ch. 16 Prop. 16.2 Fig. 16.12).
2. Any admissible `ClosedLoc` Stage-1 input carrying a Stage-1 B-boundary wall-crossing or
   self-plumbing certificate refutes GPT's single-hypothesis target and all 9 other active
   B-separation / V15 Slot 2 targets (`caseASep_refute_all_ten_targets_of_wallCrossing` /
   `_of_selfPlumbing`). -/
theorem caseASep_v15_and_GPT_collapse_summary
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :
    (CdxUltra25JointWideCoreEntry sep → CdxUltra25BSelectedCaseA sep) ∧
    (CdxUltra25BNoPuncturesOrCoreEntry sep → CdxUltra25BSelectedCaseA sep) :=
  ⟨caseASep_jointWideCoreEntry_implies_selectedCaseA,
   caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA⟩

/-- **Master `CLAUDE_LEAD_MSG_32/33` Wall-Crossing Separation & Positive-Genus Audit Summary**:
1. **Exact `Euc4` Separation (`08A` + `08B1/08B1B/08B2`)**: Uncovered `Sub25BInjGlobalWallCrossingCert`
   is unconditionally EXCLUDED on every even-cardinality / `λ_M = 0` transverse cap pair (`CaseASep_08A`),
   whereas covered `CaseASepCoveredWallCrossingCert` SURVIVES even intersections and still blocks
   all disjoint caps (explicitly separated on smooth caps in `Euc4`).
   *Honest Audit Verdict*: Neither certificate is yet instantiated on a full legal
   `TwoScaleGenuineSmoothCInfDETInput`, so `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`
   is NOT claimed refuted.
2. **Positive-Genus Upstream & `p`-Origin (`08B`)**: `a4WitnessDETInput` yields positive Stage-1 genus
   and `NoPar`, but a `.parallelTorus` puncture requires an actual Whitney-core collision (not Stage-0
   `F'` hits), and `Cdx25P1_52` closes `ChildA` + meridian endpoints once an actual `p : S2BPuncIdx Sel`
   is supplied.
3. **BKKPR Ch. 16 Prop. 16.2 Pre-Stage-1 Donor Reserve (`08C`)**: Non-vacuity of the countable
   pairwise-disjoint donor bank on `a4WitnessDETInput` clearing Stage-1 thickenings and `v0AllCapBdy Qv`. -/
theorem caseASep_msg32_wallCert_separation_and_positive_audit :
    (IsEmpty (Sub25BInjGlobalWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen) ∧
     Nonempty (CaseASepCoveredWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen)) ∧
    (let η_fill : ControlRadius := constControlRadius 1 one_pos
     let η := stage4TwoRoundEta_v4 η_fill
     let P := a4WitnessDETInput (p1aPieceInputRadius η)
     ∃ (Qv : P1APreparedStage3Output_v5 η P)
       (hLift : SwarmCliffordModelLiftEq_v5 Qv)
       (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
       (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
       (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
       Nonempty Qv.Q.S.κ ∧
       (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
       V0Stage1ClearV3_ClosedLoc ε
         (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
       Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1) ∧
       (∀ {k l : Qv.Q.S.κ} {u v : ClosedD2}, (k, u) ≠ (l, v) →
         (Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v →
         Nonempty (SwarmV5.SwarmStage1ParPunctureIdx S1)) ∧
       (∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
          (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ p : S2BPuncIdx Sel,
            ∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch p.1).genus),
              Nonempty (Extra05ESub25ChildAData D.Body) ∧
              cdx25p1_selectedPunc D p.1 j = p ∧
              0 < (D.B.branch p.1).g ∧
              Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
              Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
              (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)))) :=
  ⟨caseASep_euc4_even_inter_separates_covered_from_uncovered,
   caseASep_positiveJoint_upstream_and_p_origin_audit⟩

/-- **Master Stage-4 Parity Exclusion, Parallel-Puncture Dichotomy & Frozen V3 Prop. 16.2 Contract Audit**:
Unifies `CaseASep_08A` (even-count transverse Stage-4 B-caps exclude `Sub25BInjGlobalWallCrossingCert`),
`CaseASep_08B` (empty `.parallelTorus` forces empty `SwarmOblig2BParBranchIdx` & empty `S2BPuncIdx`),
and `CaseASep_08C` (frozen `V0CanonicalInv2V3` / `Stage2Surgery_V5` requires `openCapsAvoidAllBodies`,
`finiteAA..BB`, `hGA/hGB_openBody_clear_bB`, and `hTop_pair`, NEVER mutual cap disjointness). -/
theorem caseASep_msg33_stage4_parity_and_prop162_V3_audit
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) :
    (∀ {kx ky : Qv.Q.S.κ}
      {jx : Fin (S1.T kx).stage.toThickened.genus}
      {jy : Fin (S1.T ky).stage.toThickened.genus}
      (C₁ : SmoothCap4D ((S1.T kx).stage.toThickened.basisB jx))
      (C₂ : SmoothCap4D ((S1.T ky).stage.toThickened.basisB jy)),
      (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ s2bZopen Qv S1) →
      (∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ s2bZopen Qv S1) →
      {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.Finite →
      (∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1) →
      Even ({p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.ncard) →
      IsEmpty (Sub25BInjGlobalWallCrossingCert
        ((S1.T kx).stage.toThickened.basisB jx)
        ((S1.T ky).stage.toThickened.basisB jy)
        (s2bZopen Qv S1))) ∧
    (IsEmpty (SwarmV5.SwarmStage1ParPunctureIdx S1) →
      ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
        (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
        IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) ∧ IsEmpty (S2BPuncIdx Sel)) ∧
    V0CanonicalInv2V3 η_fill Qv hLift S1 S2_r1 :=
  ⟨fun C₁ C₂ h1 h2 hF hT hE =>
      caseASep_no_globalWallCrossing_stage4_of_even_parB C₁ C₂ h1 h2 hF hT hE,
   fun hE sep G Sel => caseASep_empty_stage2_punctures_of_empty_parTorus hE sep G Sel,
   (caseASep_prop162_frozen_V3_contract_audit W).2.2.2.2.2.2⟩

end MasterBridges

#print axioms caseASep_round1_of_inner_B_cores_and_caseA_build
#print axioms caseASep_round1_of_clean_MB1_and_caseA_build
#print axioms caseASep_widePlan_of_clean_MB1
#print axioms caseASep_round1_of_orig_M1_clean_and_caseA_build
#print axioms caseASep_fixed_sep_obstructions_summary
#print axioms caseASep_sharp_pushoff_converse_summary
#print axioms caseASep_factory_and_v14_audit_summary
#print axioms caseASep_v15_and_GPT_collapse_summary
#print axioms caseASep_msg32_wallCert_separation_and_positive_audit
#print axioms caseASep_msg33_stage4_parity_and_prop162_V3_audit

end Poincare4DModern.Core
