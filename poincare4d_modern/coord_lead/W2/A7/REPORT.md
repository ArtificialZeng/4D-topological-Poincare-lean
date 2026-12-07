STATUS: CLOSED (Poincare4DModern.Accept.{a7_closed, a7_regular_closed, a7_nonvacuous} built cleanly with fresh .olean objects and passed lead gate_file.sh closure walks: unknown=0, unsafe_or_partial=0, sorryAx_reached=false, strictly [propext, Classical.choice, Quot.sound]; helper lane closed — Frontier #7 Step3SelectedA7RawNeckProducerResidual5D itself remains open pending S3 generic partner + smooth neck assembly)

# W2-A7 Closure Report

W2-A7 (**Step 3 / blocker N4**: global, locally finite, controlled finger moves producing geometric duals) is **CLOSED** as a helper lane. All **12** `_A7_` Lean modules + `Poincare4DModern/Accept/A7.lean` (**17,050 lines** total) compile cleanly with fresh `.olean` objects, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`@[extern`, zero anonymous/global `instance` declarations (Decision 11), and strictly `[propext, Classical.choice, Quot.sound]`. `BKKPR20_Step3_A7_AttDuals5D.lean` and `Accept/A7.lean` compile under the default 200,000 heartbeats (**0** `maxHeartbeats` overrides, **0** warnings). All **29/29** frozen and protected files of `coord_lead/CHECKPOINT-20261205.md` §2 & §13 match their checkpoint SHA-256 hashes verbatim.

---

## 1. Closed Target & Acceptance Exports

- **Target residual**: `Poincare4DModern.Outer.Step3FingerMoveProducer_A7` (`Poincare4DModern/Outer/BKKPR20_Step3_A7_Interface5D.lean:59`).
- **Acceptance file**: `Poincare4DModern/Accept/A7.lean`
  - `Poincare4DModern.Accept.a7_closed : Poincare4DModern.Outer.Step3FingerMoveProducer_A7`
  - `Poincare4DModern.Accept.a7_regular_closed` (re-exporting `Poincare4DModern.Outer.exists_step3_fingerMoveProducer_regular_A7`, certifying `Function.Bijective (fderiv ℝ (chartAt Euc4 ((G.dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G.dual i) w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))` on all produced duals per `coord_lead/W2/INTERFACE_NOTES.md:1237-1246`, without modifying `Step3FingerMoveProducer_A7`)
  - `Poincare4DModern.Accept.a7_nonvacuous` (wrapping `step3GeometricDualPackage_A7_nonvacuous`)
- **Files IN PROGRESS, NOT COMPILED**: **NONE.**
- **Frontier note**: Closing W2-A7 discharges the finger-move geometric-dual prerequisite of Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`), which remains open until S3 wires generic partner perturbation and smooth double-tube neck family assembly.

---

## 2. File Inventory & SHA-256 Hashes

| # | File | Lines | SHA-256 | `.olean` Fresh |
| -: | :--- | ---: | :--- | :---: |
| 1 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_Interface5D.lean` | 249 | `379fbc942d544602c16efedfc3fa71ba4bcbaa19a43751dda98efc1f06a01b90` | Yes |
| 2 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_NonVacuity5D.lean` | 1072 | `4c2158c817736b5eadf1372a3509ecaf76faa184f11fe1985eeb8b52988a193c` | Yes |
| 3 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_Prelims5D.lean` | 1423 | `7355bdeed93f49a40f5509a5b16ff2f211d515dc3e32028b85ffdf173425ff55` | Yes |
| 4 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_WhitneyDiscInCompl5D.lean` | 1945 | `a8ff8c423cf9c00cf3887a393ee756af53621268f58ad28f9e87b1f1f041a5c6` | Yes |
| 5 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_FingerIsotopyBase5D.lean` | 700 | `7b8bf2605484c22172b439e9e7e9eb7695fc94ec6cf6ba433df13f3ce2264442` | Yes |
| 6 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_AnnularWhitneyMove5D.lean` | 2118 | `8a9b52d8b91ab4a0389853f96010e6cff60b0abce4e97c17f9ca719f40b9349d` | Yes |
| 7 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_FingerIsotopy5D.lean` | 1725 | `be295485716e36874afd61166f194990827fbfa9466be7a5d2f8f7c5694cf829` | Yes |
| 8 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_CollarSystem5D.lean` | 1439 | `8bff87b6e3033ca2a74383cacd1798c57515bb6d2d944acb5413a0465f230fb0` | Yes |
| 9 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_WhitneyFamily5D.lean` | 1355 | `523af2ef8f87ad35b6d2c633628c42e37a811e67b66c2652470e9a44276e4700` | Yes |
| 10 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_CleanDpIsotopy5D.lean` | 1950 | `70889123971daf59b81f0b404204566bf6f54619e009d641bebbd21dc5b8ba5b` | Yes |
| 11 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_BeltDuals5D.lean` | 1604 | `629110a77ea1185d23a38812c6e9da365190ba34694e9be097c9a6b2bcc5d8c1` | Yes |
| 12 | `Poincare4DModern/Outer/BKKPR20_Step3_A7_AttDuals5D.lean` | 1410 | `69910828fa9ba805ba737fe671a35e520b931570142a14d8cb93933bbe2c55bd` | Yes |
| 13 | `Poincare4DModern/Accept/A7.lean` | 60 | `f8123159c4f8f3bc5d51dbc45df5f7587aba2bf7ad474465ea1d9f0abfc91f65` | Yes |

---

## 3. Final Build, Lead Gate (`gate_file.sh`) & Integration Record

- **Build**: `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.A7` — **exit 0**, `Build completed successfully (3754 jobs)`, `AttDuals5D` built in **11s** at default 200,000 heartbeats (**0** `maxHeartbeats` overrides), **0 errors, 0 warnings** on `BeltDuals5D.lean`, `AttDuals5D.lean`, and `Accept/A7.lean`.
- **Pre-existing upstream A7 replay warnings (not in new modules)**: `CollarSystem5D.lean` (12), `FingerIsotopy5D.lean` (40), `WhitneyDiscInCompl5D.lean` (13), `WhitneyFamily5D.lean` (3), `Interface5D.lean` (2), `NonVacuity5D.lean` (1 module-import warning) — 71 pre-existing warnings total. Upstream modules `CollarSystem5D`, `FingerIsotopy5D`, and `BeltDuals5D` retain local `maxHeartbeats` overrides (`1200000`–`2400000`).
- **Lead gate (`coord_lead/tools/gate_file.sh` on `Poincare4DModern/Accept/A7.lean`, sha256 `f8123159...`)**:
  - `Poincare4DModern.Accept.a7_closed`: **PASS** (`visited=65292`, `axioms=[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`)
  - `Poincare4DModern.Accept.a7_regular_closed`: **PASS** (`visited=65282`, `axioms=[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`)
  - `Poincare4DModern.Accept.a7_nonvacuous`: **PASS** (`visited=36948`, `axioms=[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`)
- **Downstream S3 & Frontier integration audit**:
  - Combined environment (`Accept.{A7, A6b, S3, S2, S1B, Swarm_P1A_Casson}` + `SelectedA7RawNecks5D` + `A7_Interface5D` + `PreparedSmoothNeckWitness5D` + `Swarm_A7AttDuals5D`): **PASS** (`525` project modules, `50,191` constants, `0` custom axioms, `0` `sorryAx`, `0` non-`._unsafe_rec` unsafe/partial); confirmed `a7_closed` feeds `step3_prepared_producer_of_a7` and `a7_regular_closed` feeds `exists_step3_outerCollarAvoidingDuals_5d` + `step3_fixedRawGeometry` directly with zero instance/universe clash.
  - Combined frontier overlay coexistence (`Frontier_FR` + `Accept.{A7, A6b, Swarm_P1A_Casson}` + `vendor/layer_a2` + `vendor/oai_smooth_sphere`): **PASS** (`visited=121561`, `axioms=[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`).

---

## 4. Architecture of Final Modules (11–12)

1. **`BKKPR20_Step3_A7_CollarSystem5D.lean` / `BKKPR20_Step3_A7_FingerIsotopy5D.lean`** (small additive exports):
   - Added `exists_dual_collar_system_with_avoid_A7` returning `∃ CS : DualCollarSystem_A7 ..., ∀ m s, -1 < s → s < 1 → ...` (`DualCollarSystem_A7` itself is unchanged) and `exists_fig15_9_isotopy_on_whitney_with_slope_extra_4d_A7`.
2. **`BKKPR20_Step3_A7_BeltDuals5D.lean`**:
   - Proves `manifoldTransverseSign4D_stripF_const_sign_A7` (constant intersection sign along the bottom Whitney strip across conformal stereographic reparametrization) and `exists_belt_duals_by_finger_moves_A7` (Stage 1: rescale to handle tubes, pushoffs `T'`, collar system `CS`, inductive Whitney family `IWF`, dp-cleaning ambient isotopy `F_clean`, simultaneous guiding-arc Figure 15.9 finger moves `F_T` cancelling new opposite-sign crossings to `0` in `annularAlgInter`, and Whitney moves producing regular belt duals `S_dual`).
3. **`BKKPR20_Step3_A7_AttDuals5D.lean`**:
   - Proves `exists_controlled_loop_filling_compl_belt_and_att_A7` (radial coarsening `τ` + half-complement loop filling in `M \ T` + transverse smoothing + meridional capping into belt duals `S_dual` giving controlled loop filling in `M \ (S ∪ T)` with constant `r₂`-deviation `≤ 3`).
   - Factors Stage 2 into private helpers `exists_att_pushoff_collar_A7` and `exists_att_duals_from_collar_A7` (abstracting sphere families and passing explicit `ControlRadius.const` witnesses to avoid `whnf` blowup), compiling under default 200,000 heartbeats with zero `maxHeartbeats` overrides, and exports `exists_step3_fingerMoveProducer_regular_A7` and `step3FingerMoveProducer_A7`.

---

## 5. Frozen & Protected File Integrity Check (`coord_lead/CHECKPOINT-20261205.md` §2 & §13)

- **29/29 MATCH** across all 9 frozen files in §2 (`MasterReductionV2.lean`, `TwoScaleDETInterface4D.lean`, `TwoScaleProp16InterfaceV3_4D.lean`, `BKKPR20_Step3_PreparedSmoothPipelineV2_5D.lean`, `BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean`, `BKKPR20_ActiveEndToEndBridge5D.lean`, `TwoScaleProp16Interface4D.lean`, `MasterReduction.lean`, `vendor/layer_a2/SOURCES.md`) and all 20 protected files in §13 (`Accept/{A1,A2,A4,A5,A5c,A5d,A5e,A6,A8,A8b,DET,P1A,P1B,P1C,S1B,S2,S3}.lean`, `Final/Frontier_FR.lean`, `coord_lead/W2/FRONTIER.md`, `lakefile.toml`).
