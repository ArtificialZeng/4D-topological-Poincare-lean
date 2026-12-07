STATUS: CLOSED (Part 1 CLOSED & gated; Continuation 1/2 CLOSED — Module 3b + Poincare4DModern/Accept/A6b.lean compiled cleanly with fresh .olean, 0 errors, 0 warnings, default 200k heartbeats, strictly [propext, Classical.choice, Quot.sound])

# W2-A6 Closure Report (Part 1 + Continuation 1/2 Non-Vacuity Witness)

Both W2-A6 Part 1 (`Accept/A6.lean`) and W2-A6 Continuation 1/2 (`Accept/A6b.lean`: concrete non-vacuity witness for `Poincare4DModern.Outer.Step3PreparedSmoothNeckWitness5D`) are **CLOSED**. All **8** W2-A6 Lean files (**10,539 lines** total) compile cleanly with fresh `.olean` objects, default 200,000 heartbeats (**zero** `set_option maxHeartbeats`), zero `sorry`/forbidden tokens, zero anonymous or global `instance` declarations (Decision 11 — all local instances explicitly named `instChartedSpaceS2xS2_A6*` / `instIsManifoldS2xS2_A6*`), and strictly `[propext, Classical.choice, Quot.sound]`.

---

## 1. Closed Target & Acceptance Export

- **Adopted target structure**: `Poincare4DModern.Outer.Step3PreparedSmoothNeckWitness5D` (`Poincare4DModern/Outer/BKKPR20_Step3_PreparedSmoothNeckWitness5D.lean:17`).
- **Acceptance file**: `Poincare4DModern/Accept/A6b.lean`
  - `Poincare4DModern.Accept.step3PreparedSmoothNeckWitness_nonvacuous` (matching the exact existential statement required by Decision 8/9, witnessed concretely on `M = SphereS2 × SphereS2`, `ι₁ = ι₂ = χ = Unit`, `orient = orientS2xS2_A6`, `C = collar_A6`, `S_big = S_big_A6`).
- **Concrete witness definition**: `Poincare4DModern.Outer.step3PreparedSmoothNeckWitness_A6 : Step3PreparedSmoothNeckWitness5D orientS2xS2_A6 collar_A6 S_big_A6` in `Poincare4DModern/Outer/BKKPR20_Step3_A6_SmoothNeckNonVacuity5D.lean`.
- **Files IN PROGRESS, NOT COMPILED**: **NONE.**

---

## 2. File Inventory & SHA-256 Hashes

| # | File | Lines | SHA-256 | Build Log & Result | Status |
| -: | :--- | ---: | :--- | :--- | :--- |
| 1 | `Poincare4DModern/Outer/BKKPR20_Step3_A6_EuclideanNeckPrimitives5D.lean` | 474 | `381a514825efa17df27795a047047256114ca010126d118fe82b8d388504e075` | `coord_lead/W2/A6/build_primitives.log` (exit 0, 0 warn) | Part 1 CLOSED & accepted |
| 2 | `Poincare4DModern/Outer/BKKPR20_Step3_A6_EuclideanNeckModel5D.lean` | 2162 | `3ee7d152a8662406877de9f590c452de77ad942e5b28960e06eb65dd13551b39` | `coord_lead/W2/A6/build_accept_6.log` (exit 0, 15s, 0 warn) | Part 1 CLOSED & accepted |
| 3 | `Poincare4DModern/Accept/A6.lean` | 76 | `e560e370d88eb926077437c1703a6d2f75b6f73b5e385e5d372e6d5f635a3ef8` | `coord_lead/W2/A6/build_accept_6.log` (3663 jobs, 20s, exit 0, 0 warn) | Part 1 CLOSED & accepted |
| 4 | `Poincare4DModern/Outer/BKKPR20_Step3_A6_S2xS2CollarModel5D.lean` | 2625 | `71e3aff4c3aaa4a7fc3de79d30ab8045761105f4dfca8ca6d87eff11c6c8362b` | `coord_lead/W2/A6/build_m1_final.log` (3721 jobs, 8.9s, exit 0, 0 warn) | Cont. 1/2 Module 1 CLOSED |
| 5 | `Poincare4DModern/Outer/BKKPR20_Step3_A6_PreparedInputNonVacuity5D.lean` | 1886 | `ded3dc144d711755b0702f2fa6f2dc836576bbd7b4ce072f0671c872967ab0e8` | `coord_lead/W2/A6/build_m2_final.log` (3729 jobs, 22s, exit 0, 0 warn) | Cont. 1/2 Module 2 CLOSED |
| 6 | `Poincare4DModern/Outer/BKKPR20_Step3_A6_PartnerAndCharts5D.lean` | 1473 | `ecdd977aebc0a320e66b6ccc2519b76a2f87ca53d4a011ce87408ebd9c7d9895` | `coord_lead/W2/A6/build_m3a_final.log` (3745 jobs, 13s, exit 0, 0 warn) | Cont. 1/2 Module 3a CLOSED |
| 7 | `Poincare4DModern/Outer/BKKPR20_Step3_A6_SmoothNeckNonVacuity5D.lean` | 1816 | `a033ea822a130a4861c954a9151e2b2ae7b7cd2b28d4a43901405406bc262808` | `coord_lead/W2/A6/build_m3b_final.log` (3749 jobs, 13s, exit 0, 0 warn) | Cont. 1/2 Module 3b CLOSED |
| 8 | `Poincare4DModern/Accept/A6b.lean` | 27 | `05542aa8b6a1ccc2ecb8999007d4f35f1065a08ad1d8235690311af7ff92d169` | `coord_lead/W2/A6/build_accept_6b.log` (3750 jobs, 2.8s, exit 0, 0 warn) | Cont. 1/2 Acceptance CLOSED |

---

## 3. Final Build, Lead Gate (`gate_file.sh`) & Downstream Consumer Verification

- **Build**: `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.A6b` — **exit 0**, `Build completed successfully (3750 jobs)`, **0 errors, 0 warnings** across all 8 A6 files, default 200,000 heartbeats (**0** `maxHeartbeats` overrides).
- **Lead gate (`coord_lead/tools/gate_file.sh` on `Poincare4DModern/Accept/A6b.lean`, sha256 `05542aa8...`)**:
  - `Poincare4DModern.Accept.step3PreparedSmoothNeckWitness_nonvacuous`: **PASS** (`visited=43838`, `axioms=[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`), statement matches checkpoint `coord_lead/W2/A6/REPORT.md:21-33` verbatim.
- **Downstream S3 consumer test**: Verified `step3PreparedSmoothNeckWitness_A6` feeds `buildSmoothDoubleTubedCliffordDuals_4d` cleanly and coexists with `Accept.{A7, S3, S2, S1B, Swarm_P1A_Casson}` and `Final/Frontier_FR` with zero instance/import conflicts (`525` project modules audited: `0` custom axioms, `0` `sorryAx`, `0` unsafe/partial).
- **Exact `#print axioms` output (`build_accept_6b.log`)**:
  - `'Poincare4DModern.Outer.HG_A6_fderiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Outer.HL_A6_fderiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Outer.chart1_A6_HG_eq_gPos' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Outer.chart2_A6_HG_eq_gNeg' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Outer.chart1_A6_HL_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Outer.chart2_A6_HL_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Outer.step3PreparedSmoothNeckWitness_A6' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Outer.step3PreparedSmoothNeckWitness_nonvacuous_A6' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4DModern.Accept.step3PreparedSmoothNeckWitness_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]`

---

## 4. Summary of Module 3b (`BKKPR20_Step3_A6_SmoothNeckNonVacuity5D.lean`)

1. **Partner-end coordinate map `HG_A6`** (`t₀ = -1` for Neck 1 bottom `gPos`, `t₀ = 1` for Neck 2 top `gNeg`): smooth on `Metric.ball 0 r_H_A6`, exact `fderiv` at `0` (`HG_A6_fderiv_zero`), exact chart agreements `chart1_A6_HG_eq_gPos` and `chart2_A6_HG_eq_gNeg`.
2. **Clifford-torus coordinate map `HL_A6`** (`σ = 1` for Neck 1 top `L` north pole, `σ = -1` for Neck 2 bottom `L` south pole): smooth on `Metric.ball 0 r_H_A6`, exact `fderiv` at `0` (`HL_A6_fderiv_zero`, with `PL_A6_det_pos` and `KL_A6_one`), exact chart agreements `chart1_A6_HL_eq_L` and `chart2_A6_HL_eq_L`.
3. **5-zone avoidance & family assembly**: modular `HG_off_disj_cores_A6`, `HL_off_disj_cores_A6`, `neck1_avoid_rest_A6`, `neck2_avoid_rest_A6`, `neck_bij_A6`, `neck_flat_strips_A6`, `mk_neck_family_A6`, `exists_witness_A6` invoke `exists_euclidean_neck_exactBlend_interior_A6` twice and assemble `SmoothDoubleTubeNeckData.ofFlatStrips` + `SmoothDoubleTubedCliffordNeckFamily` into `step3PreparedSmoothNeckWitness_A6` and `step3PreparedSmoothNeckWitness_nonvacuous_A6`.

---

## 5. Statements Found False & Frozen/Protected File Integrity

1. Previously refuted & replaced in Part 1: `sphereLatStretch_smoothNorthCapDiskL_xy_uninverted_false_A6` (`BKKPR20_Step3_A6_EuclideanNeckPrimitives5D.lean:195`), replaced by `sphereLatStretch_smoothNorthCapDiskL_xy_A6`.
2. Adopted `Step3PreparedSmoothNeckWitness5D` is **machine-verified non-vacuous** on `S² × S²` (`χ = Unit`, `r_A6 = 0`; note multi-index `k₁ ≠ k₂` and nonzero cancelling `G`-intersections are not exercised by this minimal witness).
3. All **29/29** frozen and protected files of `coord_lead/CHECKPOINT-20261205.md` §2 & §13 match their checkpoint SHA-256 hashes verbatim.
