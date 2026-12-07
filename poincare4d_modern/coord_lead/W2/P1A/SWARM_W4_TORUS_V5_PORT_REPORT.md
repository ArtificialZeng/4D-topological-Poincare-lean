# AGY #60 — W4 Scripted Port of Frontier #3 `SwarmTorus*` Chain onto `v5_canon` (`P1AStage4TorusAttachments_v5_canon`)

**Agent**: AGY #60 (`Gemini 4 Neon (XHigh)`)
**Work Order**: `coord_lead/W2/CLAUDE_LEAD_MSG_02.md` §1c W4
**Date (UTC)**: 2026-12-06 (20:41Z)
**Status**: **COMPLETE & 4/4 ROOTED-KERNEL-GATED** (0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 custom axioms, 0 anonymous instances, 0 V4/V5 declaration clashes)

---

## Executive Summary

All four Frontier #3 milestones (the unconditional Stage 1 neck handoff plus all three Claude-gated Stage 2 / Obligation 2B reductions) have been mechanically ported onto AGY #59's W2 `v5_canon` bridge (`SwarmTorusV5Interface4D.lean` + `SwarmTorusV5Canon4D.lean`), targeting literal **`Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`**:

| # | Exported V5 Root (`Poincare4DModern.Core.*`) | Module (`Poincare4DModern/Core/...`) | V5 Visited (V4 Ref) | Axioms | Gate |
| :-: | :--- | :--- | :---: | :--- | :---: |
| 1 | `swarmV5_exists_swarmTorusStage1NeckHandoff_within_eps` | `BKKPR15_16Stage4_SwarmTorusStage1Necks4D_V5.lean` | `54431` (`54432`) | `[propext, Quot.sound, Classical.choice]` | **PASS** (`exit=0`) |
| 2 | `swarmV5_torus_v5_canon_of_oblig2B_exact_only` | `BKKPR15_16Stage4_SwarmTorusStage2Integration4D_V5.lean` | `57652` (`57654`) | `[propext, Quot.sound, Classical.choice]` | **PASS** (`exit=0`) |
| 3 | `swarmV5_oblig2B_torus_v5_canon_of_repaired_routed_oblig2B` | `BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5.lean` | `57939` (`57941`) | `[propext, Quot.sound, Classical.choice]` | **PASS** (`exit=0`) |
| 4 | `swarmV5_oblig2B_torus_v5_canon_of_embedded_caps_via_repaired` | `BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal_V5.lean` | `57982` (`57984`) | `[propext, Quot.sound, Classical.choice]` | **PASS** (`exit=0`) |

Key engineering outcomes:
- **Minimal Closure DAG Partition**: Out of 48 `BKKPR15_16Stage4_*` modules in the transitive closure of the 4 roots, **8 pure `_piece`-free geometry modules (19,830 lines)** were reused directly via their existing FRESH `.olean`s without copying, **2 V4 bridge modules** were replaced by W2's existing `SwarmTorusV5Interface4D` / `SwarmTorusV5Canon4D`, and **38 `_piece`/`_v4`-dependent modules (39,699 lines)** were mechanically generated into brand-new `*_V5.lean` files by `../tmp/port_torus_v5.py` (`sha256=a77688d0e172a84ecacc1e155149562591e41dbe10fceadf027c502f7f430f43`).
- **Zero-Projection Verification**: All 38 ported modules compiled cleanly on the first full pass with **0 projections** onto any of the 16 contraction fields removed in `P1APreparedStage3Output_piece_v5`, confirming W2's field-retention audit by full Lean kernel compilation.
- **Zero V4/V5 Declaration Clashes**: Verified by compiling a simultaneous co-import test (`/tmp/gate_w4_v5/CoImportTest.lean`) importing BOTH `BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal` (full V4 stack) AND `BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal_V5` (full V5 stack): `exit=0`, 0 errors, 0 warnings.

---

## 1. DAG Partition & SHA-256 Inventory

### 1.1 Directly Reused Pure `_piece`-Free Stage 4 Modules (8 Modules, 19,830 Lines — NOT Copied)

Comment-stripped static analysis confirmed that `SwarmShiftedClifford4D` and `SwarmTorusTubeGlue4D` mentioned V4/`_piece` tokens ONLY in docstrings; all 8 modules below are 100% `_piece`-free and imported directly from their existing compiled `.olean`s:

| # | Reused Module (`Poincare4DModern/Core/...`) | Lines | SHA-256 |
| :-: | :--- | :---: | :--- |
| 1 | `BKKPR15_16Stage4_SwarmShiftedClifford4D.lean` | 2,533 | `35b18ad7dc1ec2d07c6cd6d411a2b1b80ff2a1e46f02e32a48ba679db2d5754a` |
| 2 | `BKKPR15_16Stage4_SwarmTorusStraighten4D.lean` | 1,058 | `78e903848150df0de2c86b890e9d33c334d123f8ec5ec98454ef8c5ddcb1bf04` |
| 3 | `BKKPR15_16Stage4_SwarmContractionModel4D.lean` | 4,686 | `6be99cd99ef2d77f9d586017152c3d423335628b1cca10c31c7c83ecdce057b2` |
| 4 | `BKKPR15_16Stage4_SwarmTorusParallelCopy4D.lean` | 3,245 | `3709a517e7a2149d6ec9ecfcb1a4c37a8b5801bfdf940d7eece771728d4ebee9` |
| 5 | `BKKPR15_16Stage4_SwarmTorusStraightenPatch4D.lean` | 1,635 | `2d32efb6236d8420257d62d42acf2346341c50d36dc2e49f1535394c55f63969` |
| 6 | `BKKPR15_16Stage4_SwarmTorusTubeGlue4D.lean` | 2,981 | `4a47e9eae409444fe579dd4f560cbac1070375602b3bf6bba639ef5c87485bd4` |
| 7 | `BKKPR15_16Stage4_SwarmTorusFreshDual4D.lean` | 1,311 | `c4768249be72e5ad0f190401dd0b2cad1f624124ac80ca73c21d3d29b193d0bf` |
| 8 | `BKKPR15_16Stage4_SwarmTorusNeckDisj4D.lean` | 2,381 | `6836f98a6aa502c06924fc1aa99a53034ff6373d25d4f45a793abc0243e67172` |
| | **Total Reused Stage 4 Geometry** | **19,830** | *(all existing `.olean`s untouched)* |

In addition, all W2 bridge definitions/theorems from AGY #59's untouched `BKKPR15_16Stage4_SwarmTorusV5Interface4D.lean` (`850e5058...`, 1,081L) and `BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean` (`dad511a4...`, 1,633L) — including `P1APreparedStage3Output_piece_v5`, `P1APreparedStage3Output_v5`, `SwarmCliffordModelLiftEq_v5`, `P1APunctureChoice_piece_v5`, `P1ABaseFamily_piece_v5`, `P1ATorusChartPieces_piece_v5`, `P1ASeparatedBaseFamilies_piece_v5`, `toOG_twoRound`, `choosePunctures`, `baseFamilyBoundedAt_v3`, `nonempty_separatedBaseFamilies`, and `P1AStage4TorusAttachments_v5_canon` — are reused directly.

### 1.2 Newly Created `*_V5.lean` Ported Modules (38 Modules, 39,699 Lines — Topological Order)

All 38 modules below were mechanically generated by `../tmp/port_torus_v5.py` and compiled via single-target `lake build` with **0 errors, 0 warnings, 0 `sorry`/`admit`/`axiom`, and 0 anonymous instances**:

| # | Ported Module (`Poincare4DModern/Core/...`) | Lines | SHA-256 |
| :-: | :--- | :---: | :--- |
| 1 | `BKKPR15_16Stage4_SwarmTorusBaseControl4D_V5.lean` | 208 | `5067197f1e8ec458a8c873a3d1bd6e3f9b9ddbe0449063f38c5a0b88adc6428f` |
| 2 | `BKKPR15_16Stage4_SwarmTorusCapControl4D_V5.lean` | 198 | `2495cea3098ad8bb3dc03eeddd4bbd70677dfead2c9aa1b75a32c0ac96c13753` |
| 3 | `BKKPR15_16Stage4_SwarmTorusCapLoops4D_V5.lean` | 102 | `cc28d62a8d041d60cde2a386c24d213bbcc87c96df0d9d023a80ee24eb2e8b8c` |
| 4 | `BKKPR15_16Stage4_SwarmTorusCoreControl4D_V5.lean` | 98 | `01ab691b6b213d724058103b3b10a22d13b622089ab9c516d0cbc9036211faaf` |
| 5 | `BKKPR15_16Stage4_SwarmTorusLocalFill4D_V5.lean` | 1,331 | `c5e68aca7b7cf8a54646e8b71bb4ef37af462842bcaa99ed4095f692d77cb84b` |
| 6 | `BKKPR15_16Stage4_SwarmTorusPreparation4D_V5.lean` | 161 | `bd8e8825c543200ac72f0ef4badfb8e727c1f0624d419f63fc92d37c0d68b14e` |
| 7 | `BKKPR15_16Stage4_SwarmTorusParallelLift4D_V5.lean` | 568 | `e214df4cde8832761f012de45858f9affdff8f08acbc18471a9174b7c344efb0` |
| 8 | `BKKPR15_16Stage4_SwarmTorusClose3_01_NeckGlue_V5.lean` | 1,746 | `c671fb468112ff578b42873b1f66d9b7a10c6253f72e8832f3e3d482fe025cf9` |
| 9 | `BKKPR15_16Stage4_SwarmTorusNeckGlue4D_V5.lean` | 2,846 | `0db27a37f9889139a0a124a57bdda63af3c7bd13dd5e444ad5a95f74ae31e5d2` |
| 10 | `BKKPR15_16Stage4_SwarmTorusAmbientCharts4D_V5.lean` | 276 | `e4e06f6b77b0ad7a66f2d6ca7968fe9fbb8a2d5c829a139a0012849c631aec06` |
| 11 | `BKKPR15_16Stage4_SwarmTorusStage2Caps4D_V5.lean` | 391 | `38053d25e7b301db110d44f43c9596188a7887941029055dc59d278290b52f2b` |
| 12 | `BKKPR15_16Stage4_SwarmTorusStage2Signs4D_V5.lean` | 221 | `81afd51e29c97e4a28249cdb5992d6fabe0b6eb87a742fb12d2fa9f24b1ba360` |
| 13 | `BKKPR15_16Stage4_SwarmTorusStage2Pairing4D_V5.lean` | 896 | `027bb1d2bc5cc8066531dc21f69f247192d5d13b961679570fb7f3100cd264ef` |
| 14 | `BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D_V5.lean` | 741 | `ea6b21962428781413f1da1611a249452cd678c5a541c610ccd821ea51a3784e` |
| 15 | `BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D_V5.lean` | 557 | `4657b23e61b7064a5ed231a8995af8c39ec9a9e9e1e1377328300546f729f009` |
| 16 | `BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery_V5.lean` | 1,534 | `4f780f03ce81f4245bcfb23b8d4418e70d4abb031be1a908e99bab6cd779f35c` |
| 17 | `BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_PreparedGerm_V5.lean` | 1,061 | `70a246f04fd9c445eeb7fe32b6dab1ad5441f2700b8b7435311981bd34fbd5c6` |
| 18 | `BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom_V5.lean` | 2,017 | `fe944a90d997c358709a3f50e4dfa1f218505a406f483a9e8a0472602f831482` |
| 19 | `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly_V5.lean` | 1,632 | `53305f70397fc00ed83ea581b158c00691be693e3a8615f79510ce81bc03bad6` |
| 20 | `BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge_V5.lean` | 927 | `db04cfffa0ef7860cf81e77a382113a3e1fb76f1c02b3c77bfbb6d16c94a8c40` |
| 21 | `BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5.lean` | 1,834 | `3c98b9370677f2c692edd82e8e45c05be3f3b6c768e3ae6493dee103eaf6974d` |
| 22 | `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch_V5.lean` | 880 | `69f201cb80bcffc2527ae0d371b1cc25652ed53f400a803370ed5863c53b4945` |
| 23 | `BKKPR15_16Stage4_SwarmTorusDirectV4_CleanAndPairing_V5.lean` | 1,525 | `fe070e68473721f9e1f46372db9d07782a601f70eea46466a651d54c86246bcf` |
| 24 | **`BKKPR15_16Stage4_SwarmTorusStage1Necks4D_V5.lean`** *(Target 1)* | 2,604 | `dc08271869bc58ebdf649a01d084cde318e1a65517485daf104c37e05211ac1b` |
| 25 | `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction_V5.lean` | 2,183 | `eaff3c88370d2099d1526c57f62fb1e7b27689ac3ccb1ab8db19d87474a5e908` |
| 26 | `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration_V5.lean` | 2,426 | `ac2beb0f5741033977764aee484399d580372f5a6b977ebbeee76f8d7a37c9e3` |
| 27 | `BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction_V5.lean` | 2,163 | `9c69855ef5cb84b9481e173571c7ed27f45f7f91f96aae174c3adc905d50adc9` |
| 28 | `BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate_V5.lean` | 1,178 | `dfc845f40e77589435e991483d8fe5214c2629c0cbbfdde62a9c781b1995d7f7` |
| 29 | `BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine_V5.lean` | 980 | `be7c323a50c9f7e9167faa38df713b5ba8e8250308429c912f4e93c5902d5df7` |
| 30 | `BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation_V5.lean` | 542 | `f2c87bddee78141d2bf23b2eda4f4e1a235d74491c850c44f1b628a8eb998238` |
| 31 | `BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer_V5.lean` | 576 | `be483231282375f5c295c0880e9b66c2f9c26a9f70c2e56bb22158a938f1d092` |
| 32 | `BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit_V5.lean` | 419 | `aa6cc7303daf0db5e049c2a0cc6ec0a544cd717ce597bfbc9f9388c76d53741a` |
| 33 | **`BKKPR15_16Stage4_SwarmTorusStage2Integration4D_V5.lean`** *(Target 2)* | 1,377 | `1df49503d69ce6d169c927499e6e5c821a8207784517a590305a700c7b9a1963` |
| 34 | `BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance_V5.lean` | 696 | `ce311daec6fc1afba474a39325fec8cc14ec781513e0255c39e0fc13e9868ef6` |
| 35 | `BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine_V5.lean` | 844 | `85d5966b879fc3f26b8750cdd79a82b82f36f408b52e8c2ffd85cc03467c3c3c` |
| 36 | `BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler_V5.lean` | 723 | `da891fff46d1af62573f5666650be42530cff55e20fd601159d44ded126d677f` |
| 37 | **`BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5.lean`** *(Target 3)* | 440 | `2e5f37dcd12d6f9761aca4f757b3ab7137b24941f4fdfbb49840a3f16d1764f0` |
| 38 | **`BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal_V5.lean`** *(Target 4)* | 798 | `63a46b9822713b874407c126e204c1d7f20138c13cff17cbd6d5cd079e373e5b` |
| | **Total Ported V5 Modules** | **39,699** | *(all 38 `.olean`s FRESH)* |

### 1.3 Mechanical Porting Architecture (`../tmp/port_torus_v5.py`)

1. **Import rewiring**:
   - `SwarmTorusV4Interface4D` → `SwarmTorusV5Canon4D` (which re-exports `SwarmTorusV5Interface4D` plus the `_piece_v5` base-family stack).
   - `SwarmTorusV4Canon4D` → `SwarmTorusV5Canon4D` + `SwarmTorusParallelLift4D_V5` (preserving transitive visibility of `SwarmLiftedParallelTorus` / `swarmLiftParTorus`).
   - `SwarmTorusBaseControl4D`'s `Stage4PieceCrossPrepared4D` → `SwarmTorusV5Canon4D`.
   - Internal edges within the 38-module closure → `*_V5`; all 8 `_piece`-free Stage 4 modules and non-Stage 4 imports preserved unchanged.
2. **Bridge type rewrites**: `P1APreparedStage3Output_piece` → `_piece_v5`, `P1APreparedStage3Output_v4` → `_v5`, `P1APunctureChoice_piece` → `_piece_v5`, `P1ABaseFamily_piece` → `_piece_v5`, `P1ABaseChartOK_piece` → `_piece_v5`, `P1ATorusChartPieces_piece` → `_piece_v5`, `P1ASeparatedBaseFamilies_piece` → `_piece_v5`, `SwarmCliffordModelLiftEq` → `_v5`, `swarmLiftCliffordModel_satisfies_liftEq` → `_v5`, `P1AStage4TorusAttachments_v4_canon` → `_v5_canon`, `P1AWhitneyCompletionHyp_v4_canon` → `_v5_canon`.
3. **Deduplication on `SwarmTorusParallelLift4D_V5`**: Stripped Sections 1–2 (`ModelDisjointness` already imported via `SwarmTorusV5Canon4D`; `SwarmCliffordModelLiftEq_v5` + `obs_body_disjoint`/`obs_puncture_disjoint` already defined in `SwarmTorusV5Interface4D`).
4. **Zero-clash namespace isolation**:
   - Ported declarations live in `Poincare4DModern.Core.SwarmV5` (except `SwarmTorusCoreControl4D_V5`, whose entire body is already inside `namespace P1APreparedStage3Output_v5`).
   - Dot-notation methods on `*_v5` bridge types are declared at `_root_.Poincare4DModern.Core.<V5Type>.<method>`.
   - All 24 dot-notation methods on external types (`SmoothCap4D`, `Stage1PuncturedTubing`, `SwarmGermStraighteningData`, `SmoothEucDiffeo`) are declared at `_root_.Poincare4DModern.Core.<ExtType>.<method>_v5` so V4 and V5 never collide even when co-imported.
   - All 4 target milestones are explicitly re-exported directly in `Poincare4DModern.Core` under their required `swarmV5_*` names.

---

## 2. Verbatim Rooted Kernel Gate Outputs (`coord_lead/tools/gate_file.sh`)

All 4 target roots were independently gated with `GATE_SCRATCH=/tmp/gate_w4_v5 bash coord_lead/tools/gate_file.sh <file> <root> .lake/build/lib/lean`. Every gate returned **`exit=0`**, **`sorryAx_reached=false`**, **`unknown=0 []`**, **`unsafe_or_partial=0 []`**, and axioms strictly **`[propext, Quot.sound, Classical.choice]`**.

### 2.1 Root 1 — `Poincare4DModern.Core.swarmV5_exists_swarmTorusStage1NeckHandoff_within_eps`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage1Necks4D_V5.lean 20:39:26Z sha256=dc08271869bc58ebdf649a01d084cde318e1a65517485daf104c37e05211ac1b
WALK root=Poincare4DModern.Core.swarmV5_exists_swarmTorusStage1NeckHandoff_within_eps visited=54431
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmV5_exists_swarmTorusStage1NeckHandoff_within_eps : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η) K ι}
  (Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 η P)
  (hLift : Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv)
  (ε : Poincare4DModern.Core.SwarmV5.SwarmV4CapLabel Qv → ℝ),
  (∀ (i : Poincare4DModern.Core.SwarmV5.SwarmV4CapLabel Qv), 0 < ε i) →
    ∃ S1,
      ∀ (k : Qv.Q.S.κ) (j : Fin (Qv.Q.choosePunctures ⋯ ⋯ k).g),
        match S1.kind k j with
        |
        Poincare4DModern.Core.SwarmV5.SwarmStage1PunctureKind.localFill V fill htorus_eq hlocal_disj_retained
            hlocal_disj_otherTor hlocal_own_collar hlocal_foreign_collar hlocal_small =>
          True
        | Poincare4DModern.Core.SwarmV5.SwarmStage1PunctureKind.parallelTorus l sgn α ρ_par hα hρ0 hρ hbasisA hbasisB =>
          0 < α ∧
            α ≤ 1 / 200 ∧
              ρ_par ≤ α / 8 ∧ |8 * α| < ε ⟨l, Sum.inl (Fin.cast ⋯ 0)⟩ ∧ |(-(8 * α))| < ε ⟨l, Sum.inr (Fin.cast ⋯ 0)⟩
exit=0 20:40:06Z
```

### 2.2 Root 2 — `Poincare4DModern.Core.swarmV5_torus_v5_canon_of_oblig2B_exact_only`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D_V5.lean 20:39:26Z sha256=1df49503d69ce6d169c927499e6e5c821a8207784517a590305a700c7b9a1963
WALK root=Poincare4DModern.Core.swarmV5_torus_v5_canon_of_oblig2B_exact_only visited=57652
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5_torus_v5_canon_of_oblig2B_exact_only : (∀ (η_fill : Poincare4DModern.Core.ControlRadius)
    {M : Type} [inst : MetricSpace M] [inst_1 : SecondCountableTopology M]
    [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
    [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
    {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type}
    {P :
      Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r
        (Poincare4DModern.Core.p1aPieceInputRadius (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill) P)
    (hLift : Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv)
    (ε : Poincare4DModern.Core.SwarmV5.SwarmV4CapLabel Qv → ℝ)
    (S1 : Poincare4DModern.Core.SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (F : Poincare4DModern.Core.SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
    F.Idx = Poincare4DModern.Core.SwarmV5.SwarmCombinedCapIdx S1 →
      ∀
        (pair :
          (a b : F.Idx) →
            Poincare4DModern.Core.SwarmV5.SwarmFilledPairing r (Poincare4DModern.Core.stage4LoopFillRadius_A3 η_fill)
              Qv.Q.bodyObstacle_v4 (F.cap a).disc.core (F.cap b).disc.core
              {p |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              fun p =>
              Poincare4DModern.Core.manifoldTransverseSign4D P.orient
                (Poincare4DModern.Core.discCoreMap4D (F.cap a).disc)
                (Poincare4DModern.Core.discCoreMap4D (F.cap b).disc) ↑p.1 ↑p.2)
        (Z_fill : Set M),
        IsClosed Z_fill →
          Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
            (∀ (a b : F.Idx)
                (p :
                  ↑{p |
                      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                        (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D,
                  (∀ (z : ↑Poincare4DModern.Core.BoundaryS1),
                      D (Poincare4DModern.Core.boundaryS1ToD2 z) =
                        (Poincare4DModern.Core.whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core (↑p).1
                            (↑((pair a b).inv p)).1 (↑p).2 (↑((pair a b).inv p)).2 ⋯ ⋯)
                          z) ∧
                    Set.range ⇑D ⊆ Z_fill ∧
                      Poincare4DModern.Core.HasControlDiameter r (Poincare4DModern.Core.stage4LoopFillRadius_A3 η_fill)
                        (Set.range ⇑D)) →
              (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ),
                  (∀ (l : Qv.Q.S.κ), 0 < a_cap l) →
                    ∃ α w,
                      (∀ (l : Qv.Q.S.κ), 0 < w l) ∧
                        (∀ (l : Qv.Q.S.κ) (i : Fin (n l)),
                            0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
                          ∀ (sgn : (l : Qv.Q.S.κ) → Fin (n l) → Bool) (ρ : (l : Qv.Q.S.κ) → Fin (n l) → ℝ)
                            (hρ0 : ∀ (l : Qv.Q.S.κ) (i : Fin (n l)), 0 < ρ l i),
                            (∀ (l : Qv.Q.S.κ) (i : Fin (n l)), ρ l i ≤ w l) →
                              ∃ (hα : ∀ (l : Qv.Q.S.κ) (i : Fin (n l)), |α l i| ≤ 1 / 16) (hρ :
                                ∀ (l : Qv.Q.S.κ) (i : Fin (n l)), ρ l i ≤ 1 / 32),
                                ∃ t,
                                  (Pairwise fun a b =>
                                      Disjoint ((t a.fst a.snd).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)
                                        ((t b.fst b.snd).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)) ∧
                                    (∀ (l : Qv.Q.S.κ) (i : Fin (n l))
                                        (x : Poincare4DModern.Core.SwarmV5.SwarmStage1ParPunctureIdx S1)
                                        (hαx : |S1.parTorusAlpha x.fst ↑x.snd ⋯| ≤ 1 / 16)
                                        (hρx0 : 0 < S1.parTorusRho x.fst ↑x.snd ⋯)
                                        (hρx : S1.parTorusRho x.fst ↑x.snd ⋯ ≤ 1 / 32),
                                        Disjoint ((t l i).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)
                                          ((Poincare4DModern.Core.SwarmV5.swarmLiftParTorus Qv hLift
                                                (S1.parTorusLabel x.fst ↑⋯ ⋯) (S1.parTorusSgn x.fst ↑⋯ ⋯) hαx hρx0
                                                hρx).torusMap ''
                                            Poincare4DModern.Core.swarmFullThickTorus4D)) ∧
                                      (∀ (l : Qv.Q.S.κ) (i : Fin (n l)) (η_n : ℝ),
                                          Disjoint ((t l i).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)
                                            ((fun u =>
                                                (Qv.Q.cornerChart l).chart.scaledEmbed
                                                  (Poincare4DModern.Core.swarmBlendNeckShifted η_n (↑u, 0))) ''
                                              Poincare4DModern.Core.swarmContractionNeck)) ∧
                                        ∀ (l : Qv.Q.S.κ) (i : Fin (n l)),
                                          Disjoint ((t l i).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)
                                            Z_fill) →
                ∃ R,
                  ∀
                    (S2_r1 :
                      Poincare4DModern.Core.SwarmV5.SwarmTorusStage2BranchHandoff S1
                        (Poincare4DModern.Core.SwarmV5.swarmGuidePieceRadius η_fill)),
                    (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
                        (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (Sum.inl j)) →
                      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
                          (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (Sum.inr j)) →
                        (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
                            (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (Sum.inl j)) →
                          (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
                              (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (Sum.inr j)) →
                            Nonempty (Poincare4DModern.Core.SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)) →
  Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon
exit=0 20:39:39Z
```

### 2.3 Root 3 — `Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_repaired_routed_oblig2B`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5.lean 20:39:26Z sha256=2e5f37dcd12d6f9761aca4f757b3ab7137b24941f4fdfbb49840a3f16d1764f0
WALK root=Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_repaired_routed_oblig2B visited=57939
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_repaired_routed_oblig2B : (∀
    (η_fill : Poincare4DModern.Core.ControlRadius) {M : Type} [inst : MetricSpace M]
    [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
    [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
    {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type}
    {P :
      Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r
        (Poincare4DModern.Core.p1aPieceInputRadius (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill) P)
    (hLift : Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv)
    (ε : Poincare4DModern.Core.SwarmV5.SwarmV4CapLabel Qv → ℝ)
    (S1 : Poincare4DModern.Core.SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    (∀ (k l : Qv.Q.S.κ) (j : Fin (Qv.Q.choosePunctures ⋯ ⋯ l).g),
        Disjoint ((S1.t l).torusMap j '' Poincare4DModern.Core.modelPuncturedTorus4D)
          (Poincare4DModern.Core.SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      Poincare4DModern.Core.SwarmV5.SwarmOblig2BStage1KindClear S1 →
        (∀ (k m : Qv.Q.S.κ) (c : Poincare4DModern.Core.PreparedCapIndex (Qv.Q.transverseSurface m)),
            Disjoint (S1.B.swarmRetainedBase S1.ρ k) (Set.range ⇑(Qv.capSmooth m c).disc.framing)) →
          ∀ (F : Poincare4DModern.Core.SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
            F.Idx = Poincare4DModern.Core.SwarmV5.SwarmCombinedCapIdx S1 →
              ∀
                (pair :
                  (a b : F.Idx) →
                    Poincare4DModern.Core.SwarmV5.SwarmFilledPairing r
                      (Poincare4DModern.Core.stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4 (F.cap a).disc.core
                      (F.cap b).disc.core
                      {p |
                        (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                      fun p =>
                      Poincare4DModern.Core.manifoldTransverseSign4D P.orient
                        (Poincare4DModern.Core.discCoreMap4D (F.cap a).disc)
                        (Poincare4DModern.Core.discCoreMap4D (F.cap b).disc) ↑p.1 ↑p.2)
                (Z_fill : Set M),
                IsClosed Z_fill →
                  Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
                    (∀ (a b : F.Idx)
                        (p :
                          ↑{p |
                              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                        ∃ D,
                          (∀ (z : ↑Poincare4DModern.Core.BoundaryS1),
                              D (Poincare4DModern.Core.boundaryS1ToD2 z) =
                                (Poincare4DModern.Core.whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core (↑p).1
                                    (↑((pair a b).inv p)).1 (↑p).2 (↑((pair a b).inv p)).2 ⋯ ⋯)
                                  z) ∧
                            Set.range ⇑D ⊆ Z_fill ∧
                              Poincare4DModern.Core.HasControlDiameter r
                                (Poincare4DModern.Core.stage4LoopFillRadius_A3 η_fill) (Set.range ⇑D)) →
                      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ),
                          (∀ (l : Qv.Q.S.κ), 0 < a_cap l) →
                            ∃ α w,
                              (∀ (l : Qv.Q.S.κ), 0 < w l) ∧
                                (∀ (l : Qv.Q.S.κ) (i : Fin (n l)),
                                    0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
                                  ∀ (sgn : (l : Qv.Q.S.κ) → Fin (n l) → Bool) (ρ : (l : Qv.Q.S.κ) → Fin (n l) → ℝ)
                                    (hρ0 : ∀ (l : Qv.Q.S.κ) (i : Fin (n l)), 0 < ρ l i),
                                    (∀ (l : Qv.Q.S.κ) (i : Fin (n l)), ρ l i ≤ w l) →
                                      ∃ (hα : ∀ (l : Qv.Q.S.κ) (i : Fin (n l)), |α l i| ≤ 1 / 16) (hρ :
                                        ∀ (l : Qv.Q.S.κ) (i : Fin (n l)), ρ l i ≤ 1 / 32),
                                        ∃ t,
                                          (Pairwise fun a b =>
                                              Disjoint
                                                ((t a.fst a.snd).torusMap ''
                                                  Poincare4DModern.Core.swarmFullThickTorus4D)
                                                ((t b.fst b.snd).torusMap ''
                                                  Poincare4DModern.Core.swarmFullThickTorus4D)) ∧
                                            (∀ (l : Qv.Q.S.κ) (i : Fin (n l))
                                                (x : Poincare4DModern.Core.SwarmV5.SwarmStage1ParPunctureIdx S1)
                                                (hαx : |S1.parTorusAlpha x.fst ↑x.snd ⋯| ≤ 1 / 16)
                                                (hρx0 : 0 < S1.parTorusRho x.fst ↑x.snd ⋯)
                                                (hρx : S1.parTorusRho x.fst ↑⋯ ⋯ ≤ 1 / 32),
                                                Disjoint
                                                  ((t l i).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)
                                                  (⋯.torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)) ∧
                                              (∀ (l : Qv.Q.S.κ) (i : Fin (n l)) (η_n : ℝ),
                                                  Disjoint
                                                    ((t l i).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)
                                                    ((fun u =>
                                                        ⋯.chart.scaledEmbed
                                                          (Poincare4DModern.Core.swarmBlendNeckShifted η_n ⋯)) ''
                                                      Poincare4DModern.Core.swarmContractionNeck)) ∧
                                                ∀ (l : Qv.Q.S.κ) (i : Fin (n l)),
                                                  Disjoint
                                                    ((t l i).torusMap '' Poincare4DModern.Core.swarmFullThickTorus4D)
                                                    Z_fill) →
                        ∃ sp,
                          ∀
                            (S2_r1 :
                              Poincare4DModern.Core.SwarmV5.SwarmTorusStage2BranchHandoff S1
                                (Poincare4DModern.Core.SwarmV5.swarmGuidePieceRadius η_fill)),
                            (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
                                (h : S1.isParTorus k (Fin.cast ⋯ j)),
                                (S2_r1.GA k j).bodyCarrier ⊆ (sp.choiceA k j h).bodyEnv ∧
                                  (S2_r1.GA k j).openCapsCarrier ⊆ (sp.choiceA k j h).openCapsEnv ∧
                                    (S2_r1.GB k j).bodyCarrier ⊆ (sp.choiceB k j h).bodyEnv ∧
                                      (S2_r1.GB k j).openCapsCarrier ⊆ (sp.choiceB k j h).openCapsEnv) →
                              (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
                                  ¬S1.isParTorus k (Fin.cast ⋯ j) →
                                    (S2_r1.GA k j).bodyCarrier ⊆ S1.branchEnvA k (Fin.cast ⋯ j) ∧
                                      (S2_r1.GA k j).openCapsCarrier ⊆ S1.branchEnvA k (Fin.cast ⋯ j) ∧
                                        (S2_r1.GB k j).bodyCarrier ⊆ S1.branchEnvB k (Fin.cast ⋯ j) ∧
                                          (S2_r1.GB k j).openCapsCarrier ⊆ S1.branchEnvB k (Fin.cast ⋯ j)) →
                                Nonempty (Poincare4DModern.Core.SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)) →
  Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon
exit=0 20:39:36Z
```

### 2.4 Root 4 — `Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_embedded_caps_via_repaired`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal_V5.lean 20:39:26Z sha256=63a46b9822713b874407c126e204c1d7f20138c13cff17cbd6d5cd079e373e5b
WALK root=Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_embedded_caps_via_repaired visited=57982
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_embedded_caps_via_repaired : (∀
    (η_fill : Poincare4DModern.Core.ControlRadius) {M : Type} [inst : MetricSpace M]
    [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
    [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
    {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type}
    {P :
      Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r
        (Poincare4DModern.Core.p1aPieceInputRadius (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill) P),
    (∀ (i : Poincare4DModern.Core.SwarmV5.SwarmV4CapLabel Qv),
        Function.Injective ⇑(Qv.capSmooth i.fst i.snd).disc.framing) ∧
      (Pairwise fun i j =>
          Disjoint (Set.range ⇑(Qv.capSmooth i.fst i.snd).disc.framing)
            (Set.range ⇑(Qv.capSmooth j.fst j.snd).disc.framing)) ∧
        (∀ (k : Qv.Q.S.κ),
            Disjoint
              (⇑(Qv.capSmooth k (Sum.inl (Fin.cast ⋯ 0))).disc.framing '' {p | ↑p.1 ∈ Poincare4DModern.Core.OpenD2})
              (Qv.Q.transverseSurface k).body.thickening) ∧
          ∀ (k : Qv.Q.S.κ),
            Disjoint (⇑(Qv.capSmooth k (Sum.inr (Fin.cast ⋯ 0))).disc.framing '' {p | ‖↑p.1‖ < 1 / 2})
              (Qv.Q.transverseSurface k).body.thickening) →
  Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon
exit=0 20:39:41Z
```

---

## 3. Ready-to-Append Gate Requests for `coord_lead/W2/CLAUDE_GATE_REQUESTS.md`

*(Per exclusive write-domain rules, `coord_lead/W2/CLAUDE_GATE_REQUESTS.md` was NOT edited directly. Copy-paste the 4 entries below.)*

```text
- 2026-12-06 20:41Z | AGY #60 | W4 Frontier #3 `v5_canon` Stage 1 necks | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage1Necks4D_V5.lean` (`dc08271869bc58ebdf649a01d084cde318e1a65517485daf104c37e05211ac1b`) | root: `Poincare4DModern.Core.swarmV5_exists_swarmTorusStage1NeckHandoff_within_eps` (54431, `[propext, Quot.sound, Classical.choice]`, 0 sorry, 0 warnings) | scripted port of Claude-gated `54432` onto `P1APreparedStage3Output_v5` + `SwarmCliffordModelLiftEq_v5`.
- 2026-12-06 20:41Z | AGY #60 | W4 Frontier #3 `v5_canon` Stage 2 exact integration | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D_V5.lean` (`1df49503d69ce6d169c927499e6e5c821a8207784517a590305a700c7b9a1963`) | root: `Poincare4DModern.Core.swarmV5_torus_v5_canon_of_oblig2B_exact_only` (57652, `[propext, Quot.sound, Classical.choice]`, 0 sorry, 0 warnings) | scripted port of Claude-gated `57654` targeting literal `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`.
- 2026-12-06 20:41Z | AGY #60 | W4 Frontier #3 `v5_canon` repaired routed closer | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5.lean` (`2e5f37dcd12d6f9761aca4f757b3ab7137b24941f4fdfbb49840a3f16d1764f0`) | root: `Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_repaired_routed_oblig2B` (57939, `[propext, Quot.sound, Classical.choice]`, 0 sorry, 0 warnings) | scripted port of Claude-gated `57941` targeting literal `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`.
- 2026-12-06 20:41Z | AGY #60 | W4 Frontier #3 `v5_canon` non-vacuity seal | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal_V5.lean` (`63a46b9822713b874407c126e204c1d7f20138c13cff17cbd6d5cd079e373e5b`) | root: `Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_embedded_caps_via_repaired` (57982, `[propext, Quot.sound, Classical.choice]`, 0 sorry, 0 warnings) | scripted port of Claude-gated `57984` targeting literal `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon` (38 ported `*_V5.lean` modules, 8 pure `_piece`-free modules reused directly, 0 V4/V5 co-import clashes).
```

---

## 4. Bonus Read-Only Compatibility Audit & Handoff Spec for `#57` (`SwarmTorusGeom2B_*`)

### 4.1 Per-File `_piece`-Dependence Analysis (Read-Only Inspection)

| `#57` File | Lines | Mathematically `_piece`-Free? | Current V4 Dependency | Zero Removed-Field Projections? |
| :--- | :---: | :---: | :--- | :---: |
| `SwarmTorusGeom2B_01A_Obstruction6Audit.lean` | 407 | No (audits `SwarmOblig2BPushedRoutedSpec` on `Qv`) | Direct import of `SwarmTorusOblig2B_04A_RepairedClosers` | Yes (0 of 16) |
| `SwarmTorusGeom2B_01B_OutwardScalarLemmas.lean` | 769 | **YES (100% pure Euclidean calculus)** | Transitive ONLY via `import ...01A_Obstruction6Audit` | Yes (0 of 16) |
| `SwarmTorusGeom2B_01_OutwardCapA4D.lean` | 651 | **L1–582 pure Euclidean**; L589–641 manifold-level (`Qv`, `hLift`, `swarmLiftParTorus`) | Transitive via `01B` → `01A`; L446 uses `swarm_oblig2B_modelStage_thickening_norm_sq_le` (pure Euclidean lemma from `Oblig2B_02`) | Yes (0 of 16) |

### 4.2 Exact Module to Import & Zero-Clash Co-Import Advantage

Once `#57` reaches Stage 2 integration targeting `P1AStage4TorusAttachments_v5_canon`:
1. **Primary V5 closer module to import**:
   ```lean
   import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5
   ```
   (and `open Poincare4DModern.Core.SwarmV5` inside `#57`'s integration file so `SwarmTorusStage1NeckHandoff`, `SwarmOblig2BBranchResolution`, `SwarmOblig2BPushedRoutedSpec`, `SwarmRound2ExactCoreUpdateData`, `swarmLiftParTorus`, etc. resolve unqualified).
2. **Reuse of `swarmOutwardMeridianA` without duplication**: Because the V5 chain has **zero declaration clashes** with the V4 chain (verified by `CoImportTest.lean`), `#57` can import BOTH `BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D` (for `swarmOutwardMeridianA` and its pure Euclidean theorems) AND `BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5` in the same file — or re-anchor `01B`/`01_OutwardCapA4D` directly onto `SwarmTorusOblig2B_04A_RepairedClosers_V5` by swapping `(Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)`, `SwarmV5.swarmLiftParTorus`, and `C_A.swarmParSubCap_handle_control_v5`.

### 4.3 Exact `hOblig2B_routed_v5` Handoff Contract (and Obstruction-6-Free Alternative)

**Option A — Routed Closer (`Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_repaired_routed_oblig2B`)**:
Supply a term `hOblig2B_routed_v5` of exact type:
```lean
∀ (η_fill : ControlRadius)
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
  (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
    (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
  SwarmV5.SwarmOblig2BStage1KindClear S1 →
  (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
    (Set.range (Qv.capSmooth m c).disc.framing)) →
  ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (_hIdx : F.Idx = SwarmV5.SwarmCombinedCapIdx S1)
    (pair : ∀ a b : F.Idx,
      SwarmV5.SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
        (F.cap a).disc.core (F.cap b).disc.core
        {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
    (Z_fill : Set M),
    IsClosed Z_fill →
    Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
    (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
        (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
        (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
        Set.range D ⊆ Z_fill ∧
        HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
    (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
      ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
        (∀ l, 0 < w l) ∧
        (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
        ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
          (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
          ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
            (t : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
              (hα l i) (hρ0 l i) (hρ l i)),
            Pairwise (fun a b : Σ l, Fin (n l) =>
              Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
            (∀ l i (x : SwarmV5.SwarmStage1ParPunctureIdx S1)
                (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
              Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                  (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                    swarmFullThickTorus4D)) ∧
            (∀ l i (η_n : ℝ),
              Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                  (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
            (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
    ∃ sp : SwarmV5.SwarmOblig2BPushedRoutedSpec S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
          (S2_r1.GA k j).bodyCarrier ⊆ (sp.choiceA k j h).bodyEnv ∧
          (S2_r1.GA k j).openCapsCarrier ⊆ (sp.choiceA k j h).openCapsEnv ∧
          (S2_r1.GB k j).bodyCarrier ⊆ (sp.choiceB k j h).bodyEnv ∧
          (S2_r1.GB k j).openCapsCarrier ⊆ (sp.choiceB k j h).openCapsEnv) →
        (∀ k j, ¬ S1.isParTorus k (j.cast (sp.hG_eq k)) →
          (S2_r1.GA k j).bodyCarrier ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
          (S2_r1.GA k j).openCapsCarrier ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
          (S2_r1.GB k j).bodyCarrier ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k)) ∧
          (S2_r1.GB k j).openCapsCarrier ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k))) →
        Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
          (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
          (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
          S2_r1)
```

**Option B — Obstruction-6-Free Branch-Resolution Closer (`Poincare4DModern.Core.SwarmV5.swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B`, ALSO compiled in `04A_RepairedClosers_V5.lean` targeting `P1AStage4TorusAttachments_v5_canon`!)**:
Because `#57`'s `01A_Obstruction6Audit.lean` proved that `SwarmOblig2BPushedRoutedSpec` still forces globally embedded, pairwise-disjoint caps (Obstructions 6A/6B/6C), `#57`'s genuine non-embedded geometric Stage-2 construction can plug DIRECTLY into `SwarmV5.swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B` (identical premises to `hOblig2B_routed_v5` above, outputting `R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill)` + `SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1`), yielding literal **`Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`** directly without passing through `SwarmOblig2BPushedRoutedSpec`!

---

## 5. Kernel Hygiene & Write-Domain Audit

- **`git diff --name-only`**: **EMPTY** (0 tracked/existing/v4/frozen/W2 files modified; `SwarmTorusV5Interface4D.lean`, `SwarmTorusV5Canon4D.lean`, `SwarmTorusGeom2B_*`, `CLAUDE_GATE_REQUESTS.md`, `SWARM_STATE.md`, `Frontier_Swarm*`, `sources/`, and all `Close*` files completely untouched).
- **Sorry/Admit/Axiom scan** across all 38 `*_V5.lean` code bodies (`\b(sorry|admit|axiom)\b`): **0 matches**.
- **Anonymous instance scan** across all 38 `*_V5.lean` code bodies (`^\s*(?:(?:local|scoped|private)\s+)*instance\b`): **0 matches**.
- **Compiler diagnostics** across all 38 `*_V5.lean` modules: **0 errors, 0 warnings**.
- **Build discipline**: Single-target `lake build` only (no `lake clean`, no global `lake build`).
- **Simultaneous V4 + V5 co-import test** (`/tmp/gate_w4_v5/CoImportTest.lean`): **`exit=0`**, 0 duplicate-declaration clashes.
