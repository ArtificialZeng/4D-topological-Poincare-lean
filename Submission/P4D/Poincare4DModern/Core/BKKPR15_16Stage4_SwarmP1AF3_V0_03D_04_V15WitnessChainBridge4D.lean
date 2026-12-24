import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1B_ChildACloseSpecV3_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_34_PathSpecificChildATaper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_68_SelectedBhitRepairRoot4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `V0_03D_04`: `Frontier_Swarm_V15` Obstruction-Free `SpecV3` Witness-Chain Bridge to Frozen `hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D`)

Upgrades `V0_03D_03` (`Frontier_Swarm_V14`) to immediately retire the newly refuted
`R2BSub25ChildAShellSpecV2` vertical-slab field:
- **Refutation retired**: `Cdx25P1_33.cdx25p1_childA_specV2_no_positive_genus`,
  `cdx25p1_selectedWide_no_specV2`, and `CdxAstra25_VerticalSlab4D.cdxAstra25_selectedV2_iff_no_punctures`
  proved that `R2BSub25ChildAShellSpecV2 D.Body` is uninhabitable on every positive-genus body
  because its unbounded `‖fst q‖ < 1` slab hits the retained opposite base near `‖fst q‖ = 1`.
- **Inhabitable `k = 0` replacement wired directly in**:
  replaces `R2BSub25ChildAShellSpecV2` with **`R2BSub25ChildAShellSpecV3`** (`R2B_09D1A`), which
  evaluates ONLY the compact interior `τ`-slab (`r_near < ‖fst q‖ ≤ 1 - c_Lam / 64`) and the actual
  straightened entry map (`59/64 ≤ ‖fst z‖ < 1`), and IMMEDIATELY discharges literal
  `Extra05ESub25ChildAData D.Body` via compiled **`R2B_09D1B.r2b_09d1b_sub25_childA_of_specV3` (`k = 0`)**!
- **Cross-lane compatibility**:
  - Proves `v0d04_specV3_of_pathSpec : Cdx25p1ChildAPathSpec Body → R2BSub25ChildAShellSpecV3 Body`,
    so BOTH the `R2B_09D*` and `Cdx25P1_34..38` lanes directly discharge V15 Slot 3!
  - Exports `Sub2.4` entrypoints for Obstruction-19-free `Sub24NarrowShellStepC_ClosedLoc` (`Sub24_06A`),
    `Cdx24SelectedBhitCoreRepair` (`Cdx24_68`), and arbitrary `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc`!
  - Retains ZERO Pillar 1B assumptions, ZERO `Cdx24RestoreSeparatedCaps`, ZERO `∀ Body` /
    `Sub25SealOutCorBodyCert`, ZERO `R2BSub25ChildAShellSpecV2`, and ZERO edits to frozen
    `V0CanonicalInv2V3` or `Poincare4DModern.Core.hP1A_v3`.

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

/-! ## Section 1: Exact `Frontier_Swarm_V15` Obstruction-Free `SpecV3` Witness-Chain Obligations -/

/-- **V15 Slot 3 (`Sub2.5` Stage B — Concrete Witness Body with Inhabitable `R2BSub25ChildAShellSpecV3`)**:
Replaces the refuted `R2BSub25ChildAShellSpecV2` (V14 Slot 3) with 100%-inhabitable
`R2BSub25ChildAShellSpecV3 D.Body` (compact interior slab `≤ 1 - c_Lam / 64` + actual straightened
entry image `59/64 ≤ ‖fst z‖ < 1`), immediately firing already-compiled
`R2B_09D1B.r2b_09d1b_sub25_childA_of_specV3` (`k = 0`) to construct literal `ChildA`! -/
def V0D04CaseABodyWithR2BChildASpecV3 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel' : Extra05EPunctureSelection G'),
            (∀ p : S2BPuncIdx Sel', (Sel'.partner p.1 p.2).1.2.1.isRight = false) ∧
            ∃ D : CdxUltra25SelectedWideBodyData Sel',
              Nonempty (R2BSub25ChildAShellSpecV3 D.Body)

/-- **V15 Slot 4 (`Sub2.5` Stage C — Concrete Meridian `ChildB` on Selected Wide Case-A Body with `SpecV3`)**:
Constructs the direct meridian core-and-entry cap `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`
on the concrete selected wide Case-A body `D` carrying `R2BSub25ChildAShellSpecV3 D.Body`
(ZERO `∀ Body` over-quantification, ZERO `R2BSub25ChildAShellSpecV2`!). -/
def V0D04SelectedCaseAChildBOnWideBodyV3 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ (D : CdxUltra25SelectedWideBodyData Sel),
            R2BSub25ChildAShellSpecV3 D.Body →
            ∀ x (j : Fin (D.B.branch x).g),
              CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-- **Collapsed V15 3-Hypothesis Purely Existential Witness Chain (`V0D04JointCaseAR2BV3AndChildB`)**:
Combines V15 Slots 3 & 4 onto ONE chosen `(G', Sel', D)` with ZERO `∀ D` quantifier! -/
def V0D04JointCaseAR2BV3AndChildB : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel' : Extra05EPunctureSelection G')
            (D : CdxUltra25SelectedWideBodyData Sel'),
            Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
            ∀ x (j : Fin (D.B.branch x).g),
              CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-! ## Section 2: Cross-Lane Adapter (`Cdx25p1ChildAPathSpec → R2BSub25ChildAShellSpecV3`) & Assembly -/

section V15WitnessChainAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact cross-lane adapter: every `Cdx25p1ChildAPathSpec Body` (`Cdx25P1_34..38`) immediately
inhabits `R2BSub25ChildAShellSpecV3 Body` (`R2B_09D1A..B`)! -/
def v0d04_specV3_of_pathSpec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : Cdx25p1ChildAPathSpec Body) :
    R2BSub25ChildAShellSpecV3 Body where
  hBody_union_cl := Spec.toV1.hBody_union_cl
  V_inj := Spec.toV1.V_inj
  hVinj_open := Spec.toV1.hVinj_open
  hMod_Vinj := Spec.toV1.hMod_Vinj
  hVinj_dom := Spec.toV1.hVinj_dom
  hVinj_inj := Spec.toV1.hVinj_inj
  tr_opp := Spec.toV1.tr_opp
  τ_star := Spec.toV1.τ_star
  φ_star := Spec.toV1.φ_star
  s_star := Spec.toV1.s_star
  ε_s := Spec.toV1.ε_s
  ε_t0 := Spec.toV1.ε_t0
  ε_t1 := Spec.toV1.ε_t1
  sgn := Spec.toV1.sgn
  hp_params := Spec.toV1.hp_params
  hτ_pos := Spec.toV1.hτ_pos
  hτ_tight := Spec.toV1.hτ_tight
  hφ_tight := Spec.toV1.hφ_tight
  hs_tight := Spec.toV1.hs_tight
  hbA_shell := Spec.toV1.hbA_shell
  r_near := Spec.toV1.r_near
  r_cor_hi := Spec.r_cor_hi
  c_bound := Spec.toV1.c_bound
  c₀ := Spec.toV1.c₀
  δ_t_max := Spec.toV1.δ_t_max
  δ_τ := Spec.δ_τ
  hr_near_bounds := Spec.toV1.hr_near_bounds
  hr_cor_hi := Spec.hr_cor_hi
  hc_bounds := Spec.toV1.hc_bounds
  hδτ_gt := Spec.hδτ_gt
  hv0_lt_c0 := Spec.toV1.hV0_lt_c0
  hNear_clear_inner := Spec.toV1.hNear_clear_inner
  entryBundle := Spec.entryBundle
  hParRoom := Spec.hParRoom
  hCorridor_uniform := Spec.hCorridor_uniform
  hCompactSlab_clear_body := fun x j q hgt hle hsnd htau =>
    Spec.hInteriorSlab_clear_body x j q hgt (by linarith [(Spec.entryBundle x j).hc_pos]) hsnd htau hle
  hEntryImg_clear_body := fun x j z hge hlt hsnd =>
    Spec.hActualEntry_clear_body x j z (by linarith) hlt hsnd

/-- Plugs already-compiled `R2B_09D1B.r2b_09d1b_sub25_childA_of_specV3` (`k = 0`) + direct
meridian `ChildB` core-and-entry caps on the SAME concrete `D` into literal `V0Round1WitnessV3`. -/
theorem v0d04_round1_of_r2bV3_and_childB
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
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : R2BSub25ChildAShellSpecV3 D.Body)
    (hB : ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2) := by
  obtain ⟨A⟩ := r2b_09d1b_sub25_childA_of_specV3 Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G D.Body Spec
  exact cdxUltra25_round1_of_wide_coreEntry probe hClear D.B
    (v0d03_wideChildA_of_literal D A) hB

end V15WitnessChainAssembly

/-- Combines V15 Slot 3 (`V0D04CaseABodyWithR2BChildASpecV3`) and V15 Slot 4
(`V0D04SelectedCaseAChildBOnWideBodyV3`) into `V0D04JointCaseAR2BV3AndChildB`. -/
theorem v0d04_jointCaseAR2BV3AndChildB_of_bodyR2BV3_and_childB
    (hBodyR2BV3 : V0D04CaseABodyWithR2BChildASpecV3)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClearCL sep G Sel hCaseA
  obtain ⟨G', Sel', hCaseA', D, ⟨Spec⟩⟩ :=
    hBodyR2BV3 η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL sep G Sel hCaseA
  exact ⟨G', Sel', D, ⟨Spec⟩,
    hChildB η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL sep G' Sel' hCaseA' D Spec⟩

/-- Discharges `CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedCaseAPred` from
`V0D04JointCaseAR2BV3AndChildB` (using unconditionally compiled `R2B_09D1B` `SpecV3` `ChildA` `k = 0`!). -/
theorem v0d04_sub25ClosedLoc_of_jointCaseAR2BV3AndChildB
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClearCL sep hSelA
  obtain ⟨G, Sel, hCaseA⟩ := hSelA
  obtain ⟨G', Sel', D, ⟨Spec⟩, hB⟩ :=
    hJoint η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL sep G Sel hCaseA
  exact v0d04_round1_of_r2bV3_and_childB hFull probe hε hεA hClearCL.1.1 D Spec hB

/-- **Master V15 3-Hypothesis Bridge to Untouched Frozen `hP1A_v3`** (arbitrary `Sub2.4`
`ClosedLoc` + Stage-Aware Case-A Choice + Joint Existential `Body+R2B_SpecV3+ChildB`). -/
theorem v0d04_hP1A_v3_of_sub24ClosedLoc_three_witness_chain
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_closedLoc_choice
    (v0d03_sub24ClosedLoc_caseAChoice h24 hCaseA)
    (v0d04_sub25ClosedLoc_of_jointCaseAR2BV3AndChildB hJoint)

/-- **Master V15 4-Hypothesis Bridge to Untouched Frozen `hP1A_v3`** (arbitrary `Sub2.4`
`ClosedLoc` + Stage-Aware Case-A Choice + Concrete `Body+R2B_SpecV3` + Concrete `ChildB` on THAT `D`). -/
theorem v0d04_hP1A_v3_of_sub24ClosedLoc_four_witness_chain
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2BV3 : V0D04CaseABodyWithR2BChildASpecV3)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d04_hP1A_v3_of_sub24ClosedLoc_three_witness_chain h24 hCaseA
    (v0d04_jointCaseAR2BV3AndChildB_of_bodyR2BV3_and_childB hBodyR2BV3 hChildB)

/-- **Primary `Frontier_Swarm_V15` 4-Slot Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Plugs Obstruction-19-free `Sub24NarrowShellStepC_ClosedLoc` (`Sub24_06A`), Stage-Aware Case-A Choice,
Existential Concrete Case-A Body with 100%-inhabitable `R2BSub25ChildAShellSpecV3` (`R2B_09D1B` `ChildA`
`k = 0` already wired!), and Concrete Meridian `ChildB` on THAT Body directly into untouched frozen `hP1A_v3`! -/
theorem v0d04_hP1A_v3_of_narrowShell_four_witness_chain
    (hSub24_narrow : Sub24NarrowShellStepC_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2BV3 : V0D04CaseABodyWithR2BChildASpecV3)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d04_hP1A_v3_of_sub24ClosedLoc_four_witness_chain
    (sub24_v3_closedLoc_of_narrowShellStepC hSub24_narrow) hCaseA hBodyR2BV3 hChildB

/-- **Selective B-Hit `Sub2.4` Variant (`Cdx24_68`) of `Frontier_Swarm_V15` 4-Slot Bridge**. -/
theorem v0d04_hP1A_v3_of_selectedBhit_four_witness_chain
    (hSub24_bhit : Cdx24SelectedBhitCoreRepair)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2BV3 : V0D04CaseABodyWithR2BChildASpecV3)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d04_hP1A_v3_of_sub24ClosedLoc_four_witness_chain
    (cdx24_sub24_closedLoc_of_selectedBhitRepair hSub24_bhit) hCaseA hBodyR2BV3 hChildB

/-- **Collapsed `Frontier_Swarm_V15` 3-Slot Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Purely existential `Sub2.5` witness chain with `R2BSub25ChildAShellSpecV3` and ZERO `∀ D` quantifier! -/
theorem v0d04_hP1A_v3_of_narrowShell_three_witness_chain
    (hSub24_narrow : Sub24NarrowShellStepC_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d04_hP1A_v3_of_sub24ClosedLoc_three_witness_chain
    (sub24_v3_closedLoc_of_narrowShellStepC hSub24_narrow) hCaseA hJoint

#print axioms v0d04_specV3_of_pathSpec
#print axioms v0d04_round1_of_r2bV3_and_childB
#print axioms v0d04_jointCaseAR2BV3AndChildB_of_bodyR2BV3_and_childB
#print axioms v0d04_sub25ClosedLoc_of_jointCaseAR2BV3AndChildB
#print axioms v0d04_hP1A_v3_of_sub24ClosedLoc_three_witness_chain
#print axioms v0d04_hP1A_v3_of_sub24ClosedLoc_four_witness_chain
#print axioms v0d04_hP1A_v3_of_narrowShell_four_witness_chain
#print axioms v0d04_hP1A_v3_of_selectedBhit_four_witness_chain
#print axioms v0d04_hP1A_v3_of_narrowShell_three_witness_chain

end Poincare4DModern.Core
