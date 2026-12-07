# CLI_F3_SUB25_DIRECT_SEAL — Completion Report (`Sub25Seal_*`)

- **Lane**: `CLI_F3_SUB25_DIRECT_SEAL` (Dedicated `agy` Sub-Lemma Lane)
- **Repo**: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern` (Lean `4.35.0`)
- **Frozen-Interface Guarantee**: **ZERO edits** to `V0_03*`, `V0CanonicalInv2V3`, `Frontier_Swarm_V10`, `05E_*`, `S31C_*`, `R2B_*`, `Sub24_*`, `Cdx*`, `lakefile.toml`, or any existing file (`git diff --name-only` is empty).
- **Closure Status**: All 3 modular `<600`-line `Sub25Seal_*` Lean modules built cleanly via mandatory `lean_slot_exec.sh` queue (`exit 0`), **0 target warnings**, **0 banned tokens**, and **54 / 54** unique `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

---

## 1. Delivered Modules, Line Counts & SHA256s

| Module | Path | Lines (`<600`) | SHA256 | Build Status |
| :--- | :--- | ---: | :--- | :--- |
| `Sub25Seal_01` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D.lean` | 560 | `4f341471cdb21cbf13577d3cbcf149b36ffb3cf2bce641da9fa37de15cbebc07` | `exit 0` (4179 jobs, 0 target warnings) |
| `Sub25Seal_02A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02A_NoParWitnessAndSeam4D.lean` | 523 | `d64b85e5129bd72c80f5971e6face12c87738234b16039473ea8401be808f660` | `exit 0` (4242 jobs, 0 target warnings) |
| `Sub25Seal_02` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02_HF3Sub2NoParBridge4D.lean` | 536 | `4b6d235e496442cfc903eb7d7fb4d47653c6d7426b4eef679837669f2efe641d` | `exit 0` (4277 jobs, 0 target warnings) |

*(Note: `Sub25Seal_02_HF3Sub2NoParBridge4D` imports both `Sub25Seal_01` and `Sub25Seal_02A`, keeping every individual file strictly under 600 lines.)*

---

## 2. Architecture & Exported Theorems

### 2.1 `Sub25Seal_01_ConcreteSub25Assembly4D` — Concrete-Body `V0Sub2_5_Stage2GropeResolution_V3` Assembly
Eliminates the `∀ Body : Extra05ESub25BodyData G` over-quantification trap in `05E_04B_Assembly_4D` (Formal Obstruction 18 in `R2B_09A` / `Cdx25P1_04` / `Cdx25P1_07` / `Cdx25P1_08`): `ChildA` and `ChildB` are quantified **only** over bodies certified by the concrete body-geometry family `Spec` actually constructed.

- **Universal Concrete-Body Interface**:
  - `Sub25SealBodySpecFamily : Type 1`
  - `Sub25SealConcreteBodyFactory`, `Sub25SealConcreteChildAFactory`, `Sub25SealConcreteChildBFactory`
  - `sub25Seal_jointFactory_of_concreteSpec` → `Cdx25BJointBodyCapsFactory`
  - `sub25Seal_v3_of_concreteSpec` → literal untouched **`V0Sub2_5_Stage2GropeResolution_V3`**
  - `sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3` (automatically discharges `hRetNS` for `S31C_04B1` V2 from `probe` + `V0Stage1ClearV3`)
- **Exterior-Corridor (`OutCor` / Bumped-Shell) Certificate & Shape-Independent Exterior-Annulus Assembly (`Cdx25B_08` / `Cdx25B_09` / `Cdx25B_13`)**:
  - `Sub25SealOutCorBodyCert` (carries global `hBody_union_cl`, anti-Obstruction-18 `hBA_sub_Mopp`, `V_inj`, and `U_mer` without binding unbumped `s2bShellPinched`, avoiding Obstruction 16)
  - `Sub25SealOutCorBodyCert.hBody_clear_exact`, `Sub25SealOutCorBodyCert.hBody_disj_retBase` (inherited unconditionally from `Cdx25B_03`), `Sub25SealOutCorBodyCert.ofS31CSpec`
  - `Sub25SealConcreteExteriorAnnulusPiece`, `sub25Seal_childB_of_concreteSpec_and_annulus`, `sub25Seal_v3_of_concreteSpec_and_annulus`
  - `sub25Seal_v3_of_outCorConcreteBody` & `sub25Seal_v3_of_outCorConcreteBody_annulus` → literal untouched **`V0Sub2_5_Stage2GropeResolution_V3`**
- **Concrete `S31C` / `S32C` / `R2B` / `S31C-V2` Assemblies**:
  - `sub25Seal_childB_of_s31cPieces`, `sub25Seal_childB_of_s31cV2Pieces`
  - `sub25Seal_v3_of_s31cConcreteShell` & `sub25Seal_v3_of_s31cConcreteShell_annulus` (`Cdx25B_13.Cdx25BMeridianAnnulusPiece`)
  - `sub25Seal_v3_of_s31cConcreteShell_fourPieceChildB` (`S32C_08A` 3-piece `DualSphere`: `P1a`, `P1b`, `P1c` + `S31CSub25MeridianTubePiece`)
  - `sub25Seal_v3_of_s31cV2ConcreteShell` & `sub25Seal_v3_of_s31cV2ConcreteShell_annulus` (`Cdx25B_13.Cdx25BMeridianAnnulusPieceV2`)
  - `sub25Seal_v3_of_jointR2BS31C_pieces` & `sub25Seal_v3_of_jointR2BS31CV2_pieces`

### 2.2 `Sub25Seal_02A_NoParWitnessAndSeam4D` — `NoPar` Witness Seam & Unconditional-`Sub2.4(NoPar)` `Sub2` Closure
- `V0Round1WitnessV2Gen_NoPar`, `V0Round1WitnessV3Gen_NoPar`, `V0Round1WitnessV3_NoPar`, `V0CanonicalInv2V3_NoPar`: exact mirror of frozen `V0CanonicalInv2V3` dropping ONLY the 0-downstream-caller field `V0ValidCapBV2.hCoreDisjPar` (frozen `V0CanonicalInv2V3` remains untouched).
- `V0Round1WitnessV3Gen.toNoPar`, `V0Round1WitnessV3Gen_NoPar.toV3`, `Extra05Round1SeparatedCapsV2Gen.toNoPar`, and **`sub25Seal_inv2V3_iff_noPar_and_hCoreDisjPar`** (formal `↔`).
- `V0Sub2_5_Stage2GropeResolution_V3_NoPar_SameMB`, `sub25Seal_sub25NoPar_of_sameMB`, and **`sub25Seal_sub25V3_of_noPar_sameMB`**: proves a single `M_B`-preserving `NoPar` `Sub2.5` construction closes **both** `V0Sub2_5_Stage2GropeResolution_V3_NoPar` and literal untouched `V0Sub2_5_Stage2GropeResolution_V3`!
- **`sub25Seal_sub2ClosedLoc_noPar_of_sub25NoPar`** & **`sub25Seal_sub2ClosedLoc_noPar_of_sameMB`**: plugs unconditionally closed `Cdx24_21.cdx24_sub24_v3_closedLoc_noPar_uncond` directly in, closing `V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3_NoPar` with **ZERO `Sub2.4` hypothesis**!
- Backwards-compatible parametric wrappers: `sub25Seal_sub2ClosedLoc_noPar_of_sub24NoPar_sub25NoPar`, `sub25Seal_sub2ClosedLoc_noPar_of_parTorStepExact_sub25NoPar`.

### 2.3 `Sub25Seal_02_HF3Sub2NoParBridge4D` — Direct `hF3_sub2` & `hP1A_v3` Bridges
- **Guarded `NoPar` `Sub2.4` Upgrades (`Cdx24_13` + `Cdx24_15` Moved-Cap Protection)**:
  - `Sub25SealSepGuardPred`, `Sub25SealNoParWithGuard`, `Sub25SealNoParMovedOffShell`, `Sub25SealNoParMovedOffCarrier`, `Sub25SealNoParMovedOffNarrowShell` (`cdx24NarrowParShell`: `0 < ‖fst‖ - ‖snd‖ ≤ 1/5120`)
  - `sub25Seal_sub24ClosedLoc_of_noParMovedOffShell`, `sub25Seal_sub24ClosedLoc_of_noParMovedOffCarrier`, `sub25Seal_sub24ClosedLoc_of_noParMovedOffNarrowShell`, `sub25Seal_sub24ClosedLoc_of_noPar_and_restore`, `sub25Seal_sub24V3_of_closedLoc_and_force`
- **Unconditional-`Sub2.4(NoPar)` Direct Bridges to Literal Untouched `hF3_sub2`** (`V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`, matching `Frontier_Swarm_V10.poincare_4d_topological_of_two_atomic_open_sublemmas_SwarmV10` verbatim — plugging `Cdx24_21.cdx24_sub24_v3_closedLoc_noPar_uncond` + `Cdx24_17` with **ZERO `h24NoPar` hypothesis!**):
  - `sub25Seal_hF3_sub2_of_normalFaces_restore_concreteSpec`
  - `sub25Seal_hF3_sub2_of_normalFaces_restore_s31cConcrete`
  - `sub25Seal_hF3_sub2_of_normalFaces_restore_outCorAnnulus`
  - Plus parametric / guarded bridges: `sub25Seal_hF3_sub2_of_sub24V3_concreteSpec`, `sub25Seal_hF3_sub2_of_sub24V3_s31cConcreteShell`, `sub25Seal_hF3_sub2_of_noPar_and_concreteSpec`, `sub25Seal_hF3_sub2_of_parTorStepExact_and_s31cConcrete`, `sub25Seal_hF3_sub2_of_noParMovedOffShell_concreteSpec`, `sub25Seal_hF3_sub2_of_noParMovedOffCarrier_concreteSpec`, `sub25Seal_hF3_sub2_of_noParMovedOffNarrowShell_concreteSpec`.
- **Unconditional-`Sub2.4(NoPar)` Direct Bridges to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`** (plugging `Cdx24_21` + `Cdx24_22` + `V0_03D_02B` + `V0_03D` — **eliminating BOTH `Sub2.4 (NoPar)` AND `Cdx24Stage1ClosedLocForce` / `Cdx24Stage1NormalFaceForce`!**):
  - `sub25Seal_hP1A_v3_of_restore_concreteSpec`
  - `sub25Seal_hP1A_v3_of_restore_s31cConcreteShell`
  - `sub25Seal_hP1A_v3_of_restore_outCorAnnulus`
  - `sub25Seal_hP1A_v3_of_restore_s31cV2Annulus`
  - Plus parametric / guarded bridges: `sub25Seal_hP1A_v3_of_noPar_restore_concreteSpec`, `sub25Seal_hP1A_v3_of_noParMovedOffShell_concreteSpec`, `sub25Seal_hP1A_v3_of_noParMovedOffCarrier_concreteSpec`, `sub25Seal_hP1A_v3_of_noParMovedOffNarrowShell_concreteSpec`, `sub25Seal_hP1A_v3_of_parTorStepExact_restore_s31cConcrete`, `sub25Seal_hP1A_v3_of_hF3_sub2_exactMatch`.

---

## 3. Exact Frozen-Seam Audit (Honest Boundary Summary)

1. **`Sub2.5` (`V0Sub2_5_Stage2GropeResolution_V3`)**: The `∀ Body` over-quantification trap (Obstruction 18 / `Cdx25P1_07`–`08`) is fully bypassed across both `OutCor`/exterior-annulus bodies (`Cdx25B_08` / `Cdx25B_09` / `OutCor_01`) and `S31C`/`S31C-V2`/`R2B` concrete shell families.
2. **`Sub2.4 (NoPar)` is NOW UNCONDITIONALLY CLOSED (`Cdx24_21.cdx24_sub24_v3_closedLoc_noPar_uncond`)**:
   - Closing pure `NoPar` `Sub2` (`V0Sub2_Round1BranchHandoffV3_ClosedLoc ... V0CanonicalInv2V3_NoPar`) now requires **ONLY `Sub2.5` (`sub25Seal_sub2ClosedLoc_noPar_of_sub25NoPar`)** — **0 `Sub2.4` premises**.
   - Closing **untouched frozen `Poincare4DModern.Core.hP1A_v3`** (`sub25Seal_hP1A_v3_of_restore_*`) eliminates **both** `Sub2.4 (NoPar)` and `Cdx24Stage1ClosedLocForce` / `Cdx24Stage1NormalFaceForce`, leaving only `Cdx24RestoreSeparatedCaps` (or narrow-shell moved-cap protection `Sub25SealNoParMovedOffNarrowShell`) + concrete `Sub2.5`.
   - Closing **literal untouched `hF3_sub2`** (`sub25Seal_hF3_sub2_of_normalFaces_restore_*`) plugs in unconditional `Sub2.4 (NoPar)` and exposes the two exact frozen-interface seams (`Cdx24Stage1NormalFaceForce` on the Stage-1 input side and `Cdx24RestoreSeparatedCaps` on the `V0CanonicalInv2V3` `hCoreDisjPar` output side) + concrete `Sub2.5`.

---

## 4. Build Commands & Verbatim `#print axioms`

### Mandatory Queued Builds
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02A_NoParWitnessAndSeam4D
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02_HF3Sub2NoParBridge4D
```

### Verbatim `#print axioms` Output

#### `Sub25Seal_01_ConcreteSub25Assembly4D.lean` (19 / 19 strictly `[propext, Classical.choice, Quot.sound]`)
```text
'Poincare4DModern.Core.sub25Seal_jointFactory_of_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.Sub25SealOutCorBodyCert.hBody_clear_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.Sub25SealOutCorBodyCert.hBody_disj_retBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.Sub25SealOutCorBodyCert.ofS31CSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_outCorConcreteBody' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_childB_of_concreteSpec_and_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_concreteSpec_and_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_outCorConcreteBody_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_childB_of_s31cPieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_childB_of_s31cV2Pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_s31cConcreteShell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_s31cConcreteShell_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_s31cConcreteShell_fourPieceChildB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_s31cV2ConcreteShell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_s31cV2ConcreteShell_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_jointR2BS31C_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_v3_of_jointR2BS31CV2_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Sub25Seal_02A_NoParWitnessAndSeam4D.lean` (10 / 10 strictly `[propext, Classical.choice, Quot.sound]`)
```text
'Poincare4DModern.Core.V0Round1WitnessV3Gen.toNoPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.V0Round1WitnessV3Gen_NoPar.toV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_inv2V3_iff_noPar_and_hCoreDisjPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.Extra05Round1SeparatedCapsV2Gen.toNoPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub2ClosedLoc_noPar_of_sub24NoPar_sub25NoPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub2ClosedLoc_noPar_of_parTorStepExact_sub25NoPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub2ClosedLoc_noPar_of_sub25NoPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub25NoPar_of_sameMB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub25V3_of_noPar_sameMB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub2ClosedLoc_noPar_of_sameMB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Sub25Seal_02_HF3Sub2NoParBridge4D.lean` (25 / 25 strictly `[propext, Classical.choice, Quot.sound]`)
```text
'Poincare4DModern.Core.sub25Seal_sub24ClosedLoc_of_noParMovedOffShell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub24ClosedLoc_of_noParMovedOffCarrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub24ClosedLoc_of_noParMovedOffNarrowShell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub24ClosedLoc_of_noPar_and_restore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_sub24V3_of_closedLoc_and_force' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_sub24V3_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_sub24V3_s31cConcreteShell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_noPar_and_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_parTorStepExact_and_s31cConcrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_noParMovedOffShell_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_noParMovedOffCarrier_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_noParMovedOffNarrowShell_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_normalFaces_restore_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_normalFaces_restore_s31cConcrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hF3_sub2_of_normalFaces_restore_outCorAnnulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_noPar_restore_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_noParMovedOffShell_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_noParMovedOffCarrier_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_noParMovedOffNarrowShell_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_parTorStepExact_restore_s31cConcrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_restore_concreteSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_restore_s31cConcreteShell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_restore_outCorAnnulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_restore_s31cV2Annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.sub25Seal_hP1A_v3_of_hF3_sub2_exactMatch' depends on axioms: [propext, Classical.choice, Quot.sound]
```
