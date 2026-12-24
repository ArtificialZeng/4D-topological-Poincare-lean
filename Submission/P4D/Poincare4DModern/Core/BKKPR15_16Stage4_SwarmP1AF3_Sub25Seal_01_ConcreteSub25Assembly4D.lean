import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_13_MeridianTubeV2Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09A_Sub25ChildAAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_08A_DualSphereP1Assembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` Direct Seal — Module 01: Concrete-Body Top-Down Assembly of `V0Sub2_5_Stage2GropeResolution_V3`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D`)

Eliminates the `∀ Body : Extra05ESub25BodyData G` over-quantification trap in `05E_04B_Assembly_4D`
(cf. Formal Obstruction 18 in `R2B_09A` / `Cdx25P1_04`): literal untouched
`V0Sub2_5_Stage2GropeResolution_V3` ONLY needs `ChildA` and `ChildB` on the **concrete** body
family actually constructed, not on an arbitrary unconstrained `Body`.

Exports:
1. **Universal Concrete-Body-Predicate Interface (`Section 1`)**:
   - `Sub25SealBodySpecFamily`, `Sub25SealConcreteBodyFactory`, `Sub25SealConcreteChildAFactory`,
     `Sub25SealConcreteChildBFactory`,
   - `sub25Seal_jointFactory_of_concreteSpec` and `sub25Seal_v3_of_concreteSpec`: top-down assembly
     of literal untouched **`V0Sub2_5_Stage2GropeResolution_V3`** for ANY concrete body family
     predicate `Spec` (zero `∀ Body` over-quantification!),
   - `sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3`: extracts the foreign neck-slab clearance
     `hRetNS` required by `S31C_04B1` V2 directly from `probe` + `V0Stage1ClearV3`.
2. **Exterior-Corridor Concrete Body Certificate (`Section 2`)**:
   - `Sub25SealOutCorBodyCert`: shell-parametrization-agnostic exterior-corridor certificate
     (carrying global `Z_body` closedness, anti-Obstruction-18 `bA ⊆ M_opp`, injective Stage-1 torus
     neighborhoods `V_inj`, and control-diameter meridian neighborhoods `U_mer`, without binding
     unbumped `s2bShellPinched` so angularly-bumped / `CdxUltra25` bodies are supported directly!),
   - `Sub25SealConcreteExteriorAnnulusPiece`, `sub25Seal_childB_of_concreteSpec_and_annulus`,
     `sub25Seal_v3_of_concreteSpec_and_annulus`, `sub25Seal_v3_of_outCorConcreteBody`, and
     `sub25Seal_v3_of_outCorConcreteBody_annulus`: shape-independent exterior-annulus `ChildB`
     assembly (`Cdx25B_08` / `Cdx25B_09` / `Cdx25B_13`) directly into literal `V0Sub2_5_Stage2GropeResolution_V3`.
3. **Concrete `S31C` / `S32C` / `R2B` / `S31C-V2` Assemblies (`Section 3`)**:
   - `sub25Seal_v3_of_s31cConcreteShell` & `sub25Seal_v3_of_s31cConcreteShell_annulus`,
   - `sub25Seal_v3_of_s31cConcreteShell_fourPieceChildB`,
   - `sub25Seal_v3_of_s31cV2ConcreteShell` & `sub25Seal_v3_of_s31cV2ConcreteShell_annulus`,
   - `sub25Seal_v3_of_jointR2BS31C_pieces` & `sub25Seal_v3_of_jointR2BS31CV2_pieces`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Universal Concrete-Body-Predicate Interface & Top-Down `V0Sub2_5` Assembly -/

section ConcreteBodySpecInterface

/-- A concrete body-geometry certificate family `Spec` attached to a constructed Stage-2 body
`Body : Extra05ESub25BodyData G`. Parameterizing `ChildA` and `ChildB` over `Spec ... Body`
eliminates the vacuous/obstructed `∀ Body` quantifier from `05E_04B_Assembly_4D`. -/
abbrev Sub25SealBodySpecFamily : Type 1 :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
    Extra05ESub25BodyData G → Type

/-- Concrete Stage-2 body factory delivering BOTH `Body : Extra05ESub25BodyData G` and its concrete
geometry certificate `Spec ... Body`, retaining full `V0Stage1ClearV3`. -/
def Sub25SealConcreteBodyFactory (Spec : Sub25SealBodySpecFamily) : Prop :=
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
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∃ Body : Extra05ESub25BodyData G,
            Nonempty (Spec η_fill Qv hLift outCaps S1 sep G Body)

/-- Concrete `ChildA` factory quantified ONLY over bodies carrying `Spec ... Body`. -/
def Sub25SealConcreteChildAFactory (Spec : Sub25SealBodySpecFamily) : Prop :=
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
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∀ (Body : Extra05ESub25BodyData G),
            Spec η_fill Qv hLift outCaps S1 sep G Body →
            Nonempty (Extra05ESub25ChildAData Body)

/-- Concrete `ChildB` factory quantified ONLY over bodies carrying `Spec ... Body`. -/
def Sub25SealConcreteChildBFactory (Spec : Sub25SealBodySpecFamily) : Prop :=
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
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∀ (Body : Extra05ESub25BodyData G),
            Spec η_fill Qv hLift outCaps S1 sep G Body →
            Nonempty (Extra05ESub25ChildBData Body)

/-- Top-down joint-factory assembly for ANY concrete body certificate family `Spec`. -/
theorem sub25Seal_jointFactory_of_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    Cdx25BJointBodyCapsFactory := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel
  obtain ⟨Body, ⟨hSpec⟩⟩ := hBody η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
  exact ⟨Body,
    hChildA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hSpec,
    hChildB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hSpec⟩

/-- **Universal Concrete-Body Top-Down Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Given ANY concrete body certificate family `Spec`, a `Spec`-certified Stage-2 body factory `hBody`,
and `ChildA` / `ChildB` factories restricted ONLY to `Spec`-certified bodies, closes literal
untouched `V0Sub2_5_Stage2GropeResolution_V3` with zero `∀ Body` over-quantification! -/
theorem sub25Seal_v3_of_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  cdx25B_sub25V3_of_joint_factory (sub25Seal_jointFactory_of_concreteSpec hBody hChildA hChildB)

/-- Foreign neck-slab retained-base clearance extracted automatically from `probe` + `V0Stage1ClearV3`
(discharging `hRetNS` required by `S31C_04B1` V2 dual-sphere / meridian-tube pieces). -/
lemma sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (m l : Qv.Q.S.κ) (hml : m ≠ l) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
  extra05E_retBase_clear_foreignNeckSlab_of_probe probe
    (fun k => (hClear.1.2.2.2.2.1 k).mono_right (subset_union_right.trans subset_union_left)) m l hml

end ConcreteBodySpecInterface

/-! ## Section 2: Exterior-Corridor (`OutCor` / Bumped-Shell) Concrete Body Certificate -/

section OutCorConcreteBody

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Shell-parametrization-agnostic concrete exterior-corridor body certificate (`OutCor` /
`CdxUltra25` angularly-bumped shells OR `S31C` pinched shells). Does NOT bind unbumped
`s2bShellPinched` (avoiding Obstruction 16), while recording global `Z_body` closedness,
anti-Obstruction-18 `bA ⊆ M_opp`, injective Stage-1 torus neighborhoods `V_inj`, and
control-diameter meridian neighborhoods `U_mer`. -/
structure Sub25SealOutCorBodyCert
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  /-- Global Stage-2 body carrier union `Z_body := ⋃ y, (Body.branch y).bodyEnv` is closed. -/
  hBody_union_cl : IsClosed (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)
  /-- Anti-Obstruction-18 boundary containment: every `bA j` lies inside its opposite Round-1 cap `M_opp`. -/
  hBA_sub_Mopp : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus),
    let y := (Body.branch x).target j
    let l_y := r2bChildATargetLabel sep y
    Set.range ((Body.branch x).bA j).map ⊆ Set.range (r2bChildAMOppCap sep l_y y.2.1.isRight).disc.framing
  /-- Injective open chart neighborhoods `V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1` around Stage-1 tori. -/
  V_inj : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set Euc4
  hVinj_open : ∀ t, IsOpen (V_inj t)
  hMod_Vinj : ∀ t, modelPuncturedTorus4D ⊆ V_inj t
  hVinj_dom : ∀ t, V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1
  hVinj_inj : ∀ t, Set.InjOn ((S1.t t.1).torusMap t.2.1) (V_inj t)
  /-- Control-diameter open exterior-corridor neighborhood `U_mer x j` containing Stage-1 torus `(S1.T t.1)`. -/
  U_mer : ∀ x, Fin (Body.branch x).genus → Set M
  hUmer_open : ∀ x j, IsOpen (U_mer x j)
  hUmer_small : ∀ x j, HasControlDiameter r η (U_mer x j)
  hUmer_stage1 : ∀ x j,
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    (S1.T t.1).stage.toThickened.thickening ⊆ U_mer x j

/-- Every `Sub25SealOutCorBodyCert` automatically inherits `exactDualCore` union clearance from `Cdx25B_03`. -/
lemma Sub25SealOutCorBodyCert.hBody_clear_exact
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (_cert : Sub25SealOutCorBodyCert Body)
    (m : Qv.Q.S.κ) :
    Disjoint (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
  cdx25B_body_union_clear_exact Body m

/-- Every `Sub25SealOutCorBodyCert` automatically inherits retained-base union clearance from `Cdx25B_03`. -/
lemma Sub25SealOutCorBodyCert.hBody_disj_retBase
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (_cert : Sub25SealOutCorBodyCert Body)
    (l : Qv.Q.S.κ) :
    Disjoint (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)
      (S1.B.swarmRetainedBase S1.ρ l) :=
  cdx25B_body_union_clear_retBase Body l

/-- Any `S31CSub25ConcreteShellBodySpec Body` equipped with anti-Obstruction-18 `hBA_sub_Mopp`
immediately instantiates `Sub25SealOutCorBodyCert Body`. -/
def Sub25SealOutCorBodyCert.ofS31CSpec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : S31CSub25ConcreteShellBodySpec Body)
    (hBA_sub_Mopp : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      let y := (Body.branch x).target j
      let l_y := r2bChildATargetLabel sep y
      Set.range ((Body.branch x).bA j).map ⊆ Set.range (r2bChildAMOppCap sep l_y y.2.1.isRight).disc.framing) :
    Sub25SealOutCorBodyCert Body where
  hBody_union_cl := Spec.hBody_union_cl
  hBA_sub_Mopp := hBA_sub_Mopp
  V_inj := Spec.V_inj
  hVinj_open := Spec.hVinj_open
  hMod_Vinj := Spec.hMod_Vinj
  hVinj_dom := Spec.hVinj_dom
  hVinj_inj := Spec.hVinj_inj
  U_mer := Spec.U_mer
  hUmer_open := Spec.hUmer_open
  hUmer_small := Spec.hUmer_small
  hUmer_stage1 := Spec.hUmer_stage1

/-- Concrete body-certificate family for exterior-corridor (`OutCor` / bumped-shell) bodies. -/
abbrev sub25SealOutCorSpec : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => Sub25SealOutCorBodyCert Body

/-- **Exterior-Corridor Concrete-Body Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Assembles literal untouched `V0Sub2_5_Stage2GropeResolution_V3` from an `OutCor`-certified concrete
body family + `ChildA` on THAT body family + `ChildB` on THAT body family. -/
theorem sub25Seal_v3_of_outCorConcreteBody
    (hBody : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hChildB : Sub25SealConcreteChildBFactory sub25SealOutCorSpec) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody hChildA hChildB

/-- Shape-independent exterior-annulus `ChildB` piece quantified ONLY over `Spec`-certified bodies
(accepting `OutCor` / angularly-bumped / `CdxUltra25` shells without binding `s2bShellPinched`). -/
def Sub25SealConcreteExteriorAnnulusPiece (Spec : Sub25SealBodySpecFamily) : Prop :=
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
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∀ (Body : Extra05ESub25BodyData G),
            Spec η_fill Qv hLift outCaps S1 sep G Body →
            ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
              (j : Fin (Body.branch x).genus),
              let k_y := (s2bParBranchTorusIdx ((Body.branch x).target j)).1
              ∀ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
                (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv) k_y,
                Nonempty (Cdx25BExteriorAnnulusData Body x j Sph.D_sph)

/-- Any `S31CSub25DualSpherePieceV2` + `Sub25SealConcreteExteriorAnnulusPiece Spec` immediately
provides a concrete `Sub25SealConcreteChildBFactory Spec` (via `Cdx25B_08` + `Cdx25B_09`). -/
theorem sub25Seal_childB_of_concreteSpec_and_annulus
    {Spec : Sub25SealBodySpecFamily}
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hAnn : Sub25SealConcreteExteriorAnnulusPiece Spec) :
    Sub25SealConcreteChildBFactory Spec := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel Body hSpec
  refine cdx25B_childB_of_exteriorAnnuli Body fun x j => ?_
  obtain ⟨Sph⟩ := cdx25B_dualSphereV2_on_body hDualV2 hFull probe hClear Body
    (s2bParBranchTorusIdx ((Body.branch x).target j)).1
  exact ⟨Sph, hAnn η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hSpec x j Sph⟩

/-- **Universal Exterior-Annulus Concrete-Body Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**. -/
theorem sub25Seal_v3_of_concreteSpec_and_annulus
    {Spec : Sub25SealBodySpecFamily}
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hAnn : Sub25SealConcreteExteriorAnnulusPiece Spec) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody hChildA
    (sub25Seal_childB_of_concreteSpec_and_annulus hDualV2 hAnn)

/-- **Exterior-Corridor (`OutCor` / Bumped-Shell) Annulus Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Combines a concrete `OutCor`-certified body family + `ChildA` on THAT body + `S31CSub25DualSpherePieceV2`
+ exterior annulus on THAT body → literal untouched `V0Sub2_5_Stage2GropeResolution_V3`! -/
theorem sub25Seal_v3_of_outCorConcreteBody_annulus
    (hBody : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hAnn : Sub25SealConcreteExteriorAnnulusPiece sub25SealOutCorSpec) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec_and_annulus hBody hChildA hDualV2 hAnn

end OutCorConcreteBody

/-! ## Section 3: Concrete `S31C` / `S32C` / `R2B` / `S31C-V2` Assemblies into Literal `V0Sub2_5` -/

section ConcreteShellAssemblies

/-- Concrete body-certificate family carrying `S31CSub25ConcreteShellBodySpec`. -/
abbrev sub25SealS31CSpec : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => S31CSub25ConcreteShellBodySpec Body

/-- Concrete body-certificate family carrying `S31CSub25ConcreteShellBodySpecV2`. -/
abbrev sub25SealS31CV2Spec : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => S31CSub25ConcreteShellBodySpecV2 Body

/-- Concrete body-certificate family carrying joint `(R2BSub25ChildAShellSpec, S31CSub25ConcreteShellBodySpec)`. -/
abbrev sub25SealJointR2BS31CSpec : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body =>
    R2BSub25ChildAShellSpec Body × S31CSub25ConcreteShellBodySpec Body

/-- Concrete body-certificate family carrying joint `(R2BSub25ChildAShellSpec, S31CSub25ConcreteShellBodySpecV2)`. -/
abbrev sub25SealJointR2BS31CV2Spec : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body =>
    R2BSub25ChildAShellSpec Body × S31CSub25ConcreteShellBodySpecV2 Body

/-- Any `S31CSub25DualSpherePiece` + `S31CSub25MeridianTubePiece` immediately provides a concrete
`Sub25SealConcreteChildBFactory sub25SealS31CSpec` (quantified ONLY over `S31C`-certified bodies). -/
theorem sub25Seal_childB_of_s31cPieces
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    Sub25SealConcreteChildBFactory sub25SealS31CSpec := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel Body Spec
  obtain ⟨ownProbe, hS1_own⟩ := hClear.2.2.2
  exact s31c_sub25_childB_of_pieces hDual hTube Qv hLift hFull outCaps ownProbe S1 hS1_own sep G Body Spec

/-- Any V2 `S31CSub25DualSpherePieceV2` + `S31CSub25MeridianTubePieceV2` immediately provides a concrete
`Sub25SealConcreteChildBFactory sub25SealS31CV2Spec` (automatically deriving `hRetNS` from `probe` +
`V0Stage1ClearV3`). -/
theorem sub25Seal_childB_of_s31cV2Pieces
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hTubeV2 : S31CSub25MeridianTubePieceV2) :
    Sub25SealConcreteChildBFactory sub25SealS31CV2Spec := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel Body Spec
  obtain ⟨ownProbe, hS1_own⟩ := hClear.2.2.2
  exact s31c_sub25_childB_v2_of_pieces hDualV2 hTubeV2 Qv hLift hFull outCaps ownProbe S1 hS1_own
    (sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear) sep G Body Spec

/-- **Concrete `S31C` Shell Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Takes a concrete `S31CSub25ConcreteShellBodySpec`-carrying body family + concrete `ChildA` on THAT
body family + `S31CSub25DualSpherePiece` + `S31CSub25MeridianTubePiece` and directly closes literal
untouched **`V0Sub2_5_Stage2GropeResolution_V3`**! -/
theorem sub25Seal_v3_of_s31cConcreteShell
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody hChildA (sub25Seal_childB_of_s31cPieces hDual hTube)

/-- **4-Piece `ChildB` (`S32C_08A`) Concrete `S31C` Shell Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Splits `S31CSub25DualSpherePiece` into `S32C_08A`'s three pieces (`P1a`, `P1b`, `P1c`) +
`S31CSub25MeridianTubePiece` on a concrete `S31C` shell body family + concrete `ChildA`. -/
theorem sub25Seal_v3_of_s31cConcreteShell_fourPieceChildB
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hP1a : S32CSub25P1a_LocalizedDualSphere)
    (hP1b : S32CSub25P1b_ConvexBallPairingEngine)
    (hP1c : S32CSub25P1c_StraightenAndPuncture)
    (hTube : S31CSub25MeridianTubePiece) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_s31cConcreteShell hBody hChildA
    (s32c_sub25_P1_dualSphere_of_pieces hP1a hP1b hP1c) hTube

/-- **Concrete `S31C-V2` Shell Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Plugs `S31C_04B1` V2 dual-sphere + meridian-tube pieces directly into literal
`V0Sub2_5_Stage2GropeResolution_V3` on a concrete `S31CSub25ConcreteShellBodySpecV2` body family. -/
theorem sub25Seal_v3_of_s31cV2ConcreteShell
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CV2Spec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CV2Spec)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hTubeV2 : S31CSub25MeridianTubePieceV2) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody hChildA (sub25Seal_childB_of_s31cV2Pieces hDualV2 hTubeV2)

/-- **Joint `R2B + S31C` Piece-Level Concrete Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Plugs `R2B_09A` (`P₁`, `P₂`) for `ChildA` and `S31C_04B0` (`P₁`, `P₂`) for `ChildB` on a single
jointly certified concrete shell body family `(R2BSub25ChildAShellSpec × S31CSub25ConcreteShellBodySpec)`. -/
theorem sub25Seal_v3_of_jointR2BS31C_pieces
    (hBody : Sub25SealConcreteBodyFactory sub25SealJointR2BS31CSpec)
    (hA1 : R2BChildAPiece1_ModelTaperMap)
    (hA2 : R2BChildAPiece2_CapFromModelTaper)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody
    (fun _ _ _ _ _ _ _ _ _ _ Qv hLift hFull outCaps probe _ hε hεA S1 hClear sep G _ Body Specs =>
      r2b_sub25_childA_of_pieces hA1 hA2 Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Body Specs.1)
    (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull outCaps probe _ hε hεA S1 hClear sep G Sel Body Specs =>
      sub25Seal_childB_of_s31cPieces hDual hTube η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
        Body Specs.2)

/-- **Joint `R2B + S31C-V2` Piece-Level Concrete Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`**:
Plugs `R2B_09A` (`P₁`, `P₂`) for `ChildA` and `S31C_04B1` V2 (`P₁`, `P₂`) for `ChildB` on a single
jointly certified concrete shell body family `(R2BSub25ChildAShellSpec × S31CSub25ConcreteShellBodySpecV2)`. -/
theorem sub25Seal_v3_of_jointR2BS31CV2_pieces
    (hBody : Sub25SealConcreteBodyFactory sub25SealJointR2BS31CV2Spec)
    (hA1 : R2BChildAPiece1_ModelTaperMap)
    (hA2 : R2BChildAPiece2_CapFromModelTaper)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hTubeV2 : S31CSub25MeridianTubePieceV2) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody
    (fun _ _ _ _ _ _ _ _ _ _ Qv hLift hFull outCaps probe _ hε hεA S1 hClear sep G _ Body Specs =>
      r2b_sub25_childA_of_pieces hA1 hA2 Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Body Specs.1)
    (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull outCaps probe _ hε hεA S1 hClear sep G Sel Body Specs =>
      sub25Seal_childB_of_s31cV2Pieces hDualV2 hTubeV2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
        Body Specs.2)

/-- **Concrete `S31C` Shell Annulus Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`** (`Cdx25B_13`). -/
theorem sub25Seal_v3_of_s31cConcreteShell_annulus
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hDual : S31CSub25DualSpherePiece)
    (hAnn : Cdx25BMeridianAnnulusPiece) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_s31cConcreteShell hBody hChildA hDual (cdx25B_meridianTubePiece_of_annulus hAnn)

/-- **Concrete `S31C-V2` Shell Annulus Assembly of Literal `V0Sub2_5_Stage2GropeResolution_V3`** (`Cdx25B_13`). -/
theorem sub25Seal_v3_of_s31cV2ConcreteShell_annulus
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CV2Spec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CV2Spec)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hAnnV2 : Cdx25BMeridianAnnulusPieceV2) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_s31cV2ConcreteShell hBody hChildA hDualV2 (cdx25B_meridianTubePieceV2_of_annulus hAnnV2)

end ConcreteShellAssemblies

#print axioms sub25Seal_jointFactory_of_concreteSpec
#print axioms sub25Seal_v3_of_concreteSpec
#print axioms sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3
#print axioms Sub25SealOutCorBodyCert.hBody_clear_exact
#print axioms Sub25SealOutCorBodyCert.hBody_disj_retBase
#print axioms Sub25SealOutCorBodyCert.ofS31CSpec
#print axioms sub25Seal_v3_of_outCorConcreteBody
#print axioms sub25Seal_childB_of_concreteSpec_and_annulus
#print axioms sub25Seal_v3_of_concreteSpec_and_annulus
#print axioms sub25Seal_v3_of_outCorConcreteBody_annulus
#print axioms sub25Seal_childB_of_s31cPieces
#print axioms sub25Seal_childB_of_s31cV2Pieces
#print axioms sub25Seal_v3_of_s31cConcreteShell
#print axioms sub25Seal_v3_of_s31cConcreteShell_annulus
#print axioms sub25Seal_v3_of_s31cConcreteShell_fourPieceChildB
#print axioms sub25Seal_v3_of_s31cV2ConcreteShell
#print axioms sub25Seal_v3_of_s31cV2ConcreteShell_annulus
#print axioms sub25Seal_v3_of_jointR2BS31C_pieces
#print axioms sub25Seal_v3_of_jointR2BS31CV2_pieces

end Poincare4DModern.Core
