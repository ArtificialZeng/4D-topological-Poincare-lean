# HANDOFF — LEAD-R17-H2-FIT (combined: parent T1–T3 + continuation 2 `t4` T4)

- **Parent scope (read-only, T1–T3, session 1)**: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r17_h2_fit`
- **Continuation 2 scope (T4, session 2, Gemini 4 Neon)**: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r17_h2_fit/t4`
- **Adversarial review verdict (`t4/TRUTH.md`)**: **SURVIVES** — `designedFitR2` carries all certificates needed by T4 across all four roles and all indices (including index zero); no R3 supplier revision is needed.
- **Canonical witness**: `Poincare4D.H2N.jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X` (with `rfl` recovery of the old R1 layout via `jointLayoutOf_designedFit`, `jointSlabsOf_designedFit`, `jointPushOf_designedFit`).
- **R2 adoption status**: **READY FOR ADOPTION** (`a2_on_jointR2` officially exit 0, independently audited with exact `isDefEq` frozen `A2TargetR2` type; non-vacuity compiled at index 0 and positive indices).
- **Combined kernel audit (`t4/dev/probe/AuditAllT4.lean`, run `076-AuditAllT4`, exit 0)**: all 15 official modules (6 parent + 9 `t4`) import cleanly together in one environment; **538 declarations**, zero `sorry`/`admit`/`unsafe`/`partial`/`implemented_by`/`native_decide`/`termination_by`/`_unsafe_rec`, only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and all 15 `build/*-001.json` receipts have `exit_code = 0` matching current source SHA-256 hashes.

---

## 1. GATE ROOTS & PROVED RESULTS (unconditional, official build exit 0)

### Parent scope (`lead_r17_h2_fit`, T1–T3 — 6 official modules, independently audited)

| Target | Fully qualified theorem / definition | Module | Receipt (`exit_code = 0`) |
|---|---|---|---|
| **T1** | `Poincare4D.H2N.designedFitR2`, `designedFitR2_zero_no_extra`, `designedFitR2_b` | `H2NFitR2` | `../build/H2NFitR2-001.json` |
| **T2** | `Poincare4D.H2N.jointLayoutOf`, `jointSlabsOf`, `jointPushOf`, `a2_on_jointOf` | `H2NLayoutOf` | `../build/H2NLayoutOf-001.json` |
| **T2 (gate root)** | `Poincare4D.H2N.a2_on_jointR2 : A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X)` | `H2NA2R2` | `../build/H2NA2R2-001.json` |
| **T2 (R1 recovery)** | `Poincare4D.H2N.jointLayoutOf_designedFit`, `jointSlabsOf_designedFit`, `jointPushOf_designedFit` (`rfl`) | `H2NA2R2` | `../build/H2NA2R2-001.json` |
| **T3** | `Poincare4D.H2N.joint_y_chamber_chartR2`, `joint_q_chamber_chartR2`, `joint_chambers_nonemptyR2`, index-zero Q⁺ bevel charts | `H2NChartsR2` | `../build/H2NChartsR2-001.json` |
| **T3** | `Poincare4D.H2N.slab_interior_chartR2`, `joint_y_piece_of_slab_wall_chartsR2`, `joint_q_piece_of_slab_wall_chartsR2` | `H2NSlabChartsR2` | `../build/H2NSlabChartsR2-001.json` |
| **T3** | `Poincare4D.H2N.joint_slab_wall_product_readR2`, `joint_slab_wall_residentR2_zero_away`, `away_zero_frontier` | `H2NWallReadR2` | `../build/H2NWallReadR2-001.json` |

### Continuation 2 scope (`lead_r17_h2_fit/t4`, T4 — 9 official modules)

| Target | Fully qualified theorem / definition | Module | Receipt (`exit_code = 0`) |
|---|---|---|---|
| **T4(a)** | `Poincare4D.H2N.slab_wall_rim_chart_general`, `slab_indoor_not_boundary`, `capPt_smoothAt` | `H2NWallChartCore` | `build/H2NWallChartCore-001.json` |
| **T4(a) (PROVED)** | `Poincare4D.H2N.slab_wall_rim_chartR2`, `joint_y_wall_chartR2`, `joint_q_wall_chartR2`, `joint_y_pieceR2_nonempty`, `joint_q_pieceR2_nonempty` (`Nonempty (CorneredPiece ((jointLayoutR2 O B X).Yplus/Qplus i).carrier)` for all `i ≥ 0` including `i = 0`) | `H2NWallChartsR2` | `build/H2NWallChartsR2-001.json` |
| **T4(b) infra** | `Poincare4D.H2N.instIsManifoldFiveModel`, `contMDiff_native_to_five`, `toFiveField_smooth`, `dfV_toFiveField`, `mfderiv_toFiveField`, `integralCurveOn_toFiveField`, `smooth_cutoff_on_W`, `joint_frontier_markedR2`, `joint_side_residentsR2`, `slab_pocketOf` | `H2NModelBridge` | `build/H2NModelBridge-001.json` |
| **T4(b) gluing** | `Poincare4D.H2N.ComponentCollarData`, `ComponentCollarData.toMarkedCollarSupply`, `sumCorneredPiece`, `sumCollaredFace` | `H2NDisjointSupply` | `build/H2NDisjointSupply-001.json` |
| **T4(b) gluing** | `Poincare4D.H2N.ComponentCollarData.disjointUnion_exists`, `ComponentCollarData.disjointUnion`, `disjointUnion_height_left`, `disjointUnion_height_right`, `disjointUnion_side` | `H2NDisjointBands` | `build/H2NDisjointBands-001.json` |
| **T4(b) short slabs** | `Poincare4D.H2N.Ball4` smooth `ChartedSpace (EuclideanHalfSpace 4)` + `IsManifold (𝓡∂ 4) ∞`, `ballVal_smooth`, `ballVal_tangent`, `ball_contMDiffAt_of_ambient` | `H2NBallModel` | `build/H2NBallModel-001.json` |
| **T4(b) short slabs** | `Poincare4D.H2N.ballCyl_lowerCollar`, `ballCyl_upperCollar`, `ballCyl_sideCollar` (all three `CollaredFace`s on `Ball4 × unitInterval`), `collaredFace_tangent_of_collar`, `contMDiffAt_halfSpace1`, `contMDiffAt_to_opens` | `H2NBallCollars` | `build/H2NBallCollars-001.json` |
| **T4(b) short slabs** | `Poincare4D.H2N.ballSlabHomeo`, `ballSlab_piece`, `ballSlab_lowerCollar`, `ballSlab_upperCollar`, `ballSlab_sideCollar`, `ballToBase_frontier_iff`, `transportCollaredFace` (all three `CollaredFace`s + `CorneredPiece` on every coordinate-ball short slab) | `H2NSlabCollarR2` | `build/H2NSlabCollarR2-001.json` |
| **T4(b) short slabs** | `Poincare4D.H2N.ballSlab_field_exists` (global smooth vector field `V` on `W U` with `dfV fiveModel (slabHeight O i j) (toFiveField V) = -1` on `(ballSlab O i B).carrier`, exact `IsMIntegralCurveOn` along `slabLine`, and global smooth tangent curve inside `.side \ (.lower ∪ .upper)`) | `H2NSlabBandsR2` | `build/H2NSlabBandsR2-001.json` |

---

## 2. NON-VACUITY LABELS & COMPILED PRODUCERS

Every PROVED result above is **NON-VACUOUS** on the actual anchored object `O : AnchoredOutput seed` and canonical layout `jointLayoutR2 O B X`, with compiled witnesses verified in `t4/dev/probe/AuditAllT4.lean`:

- **`designedFitR2` / `a2_on_jointR2`**: inhabited for every `O : AnchoredOutput seed` and every `B, X : ℕ → RelTriad U` (`designedFitR2_zero_no_extra O`, `a2_on_jointR2 O B X`).
- **Index-0 `yAway` slab wall & product read**: explicitly inhabited by `joint_slab_wall_residentR2_zero_away O B X` (produces a point `x ∈ ((jointLayoutR2 O B X).Yplus 0).carrier` on the `yAway` wall at height `1/2`), resolving the R1 obstruction.
- **T4(a) `CorneredPiece` on `Yplus i` and `Qplus i`**: inhabited for EVERY `i : ℕ` (including `i = 0`) by `joint_y_pieceR2_nonempty O B X i` and `joint_q_pieceR2_nonempty O B X i`; carriers and side faces are nonempty at every `i` by `joint_chambers_nonemptyR2` and `joint_side_residentsR2 O B X i`.
- **T4(b) ball-slab collars & vertical field (`ballSlab_lowerCollar`, `ballSlab_upperCollar`, `ballSlab_sideCollar`, `ballSlab_field_exists`)**: applies directly to every `CoordinateFootprint` of `designedFitR2 O i` — single-ball `yAway` at `i = 0` (`bottomResident`), two disjoint balls `yAway` at `i > 0` (`bottomResident`, `E` from `fit_positive_away_clearance`), and single-ball `yToward`, `qAway`, `qToward` at every `i ≥ 0`.
- **T4(b) disjoint-union gluing (`ComponentCollarData.disjointUnion`, `toMarkedCollarSupply`)**: non-vacuous once each summand (`ComponentCollarData`) is supplied (all short-slab components have collars + vertical field proved above; the protected-band wrapper and raw-chamber components remain open below).

---

## 3. REDUCED RESULTS (with exact remaining hypotheses)

- **`A3Target` on `jointLayoutR2 O B X`**: **REDUCED** (via accepted `Poincare4D.H2K.a3_from_jointMarkSupply` + our official `ComponentCollarData.disjointUnion` and `ComponentCollarData.toMarkedCollarSupply` in `H2NDisjointSupply` / `H2NDisjointBands`) to producing `ComponentCollarData` on:
  1. Each short-slab component `ballSlab O i B` (already has `CorneredPiece`, all three `CollaredFace`s, smooth `slabHeight`, and global smooth vertical field `V` with `dfV = -1`, exact integral curves, and side-tangent curves proved officially in `H2NSlabCollarR2` + `H2NSlabBandsR2`; only the `A3ProtectedBands` packaging + 4-role disjoint-union assembly remains unbuilt), and
  2. The two pushed raw chambers `markImage (rawMotionAt O i) (ySpec O i).rawMarking` and `markImage (rawMotionAt O i) (qSpec O i).rawMarking` for every `i : ℕ` (namely: `CorneredPiece`, three `CollaredFace`s, `A3ProductGerm`, and `A3ProtectedBands` on each pushed raw chamber).

---

## 4. REFUTED STATEMENTS

None. Adversarial review of `designedFitR2` (`t4/TRUTH.md`) confirmed that no certificate is missing at index 0 or positive indices across all four roles.

---

## 5. NOT BUILT MATERIAL (zero credit — drafts in `t4/dev/probe/` only)

All files below live exclusively in `t4/dev/probe/` (`t4/source/` contains ONLY the 9 exit-0 official modules above):

1. `t4/dev/probe/H2NSlabSupplyR2.lean` — draft of `ComponentCollarData.castEq` and `ballSlab_collarData_exists` (packages `H2NSlabCollarR2` + `H2NSlabBandsR2` into `ComponentCollarData (ballSlab O i B)` with `δ = 1/4`, `near = K_midᶜ`, and interior half-height off-side seed). Hit the 240s tactic timeout inside the single 340-line `ballSlab_collarData_exists` theorem (run `071`); **NOT BUILT**.
2. `t4/dev/probe/H2NSlabRolesR2.lean` — draft of `slabTriadR2_collarData_exists` (all 4 roles, every `i ≥ 0`), `ySlabMarksR2_collarData_exists`, `qSlabMarksR2_collarData_exists`, `jointMarkSupplyR2_of_chambers`, and `a3_on_jointR2_of_chambers` (depends on `H2NSlabSupplyR2`); **NOT BUILT**.
3. `t4/dev/probe/H2NChamberPieceR2.lean` — unprobed draft of `yChamber_piece`, `qChamber_piece` (clopen restriction of `ShellLocalChart`), `yChamber_frontier`, `qChamber_frontier`, and `chamber_lower_upper_disjoint`; **NOT BUILT**.
4. `t4/dev/probe/H2NChamberBevelR2.lean` — unprobed draft of `ySpec_bevel_cross`, `qSpec_bevel_cross`, `rawMotionAt_sideBand_read`, `bevelVertField`, `bevelVertField_smooth`, and `bevelVertField_derivs` (`dS(V) = 0`, `dh(V) = -1` on `B.boxContainer`); **NOT BUILT**.
5. **Not yet written**: chamber-level global smooth defining functions `ρ_L, ρ_U`, global height `h = ρ_L / (ρ_L + ρ_U)`, glued vertical field `V` + `nativeFlowFamily_exists` protected bands, and the three `CollaredFace`s (`lower`, `upper`, `side`) on `yChamber O i` and `qChamber O i`.

---

## 6. WHAT TO DO NEXT & WHAT THE LEAD MUST DECIDE

### Lead decision required
- **Adopt layout revision R2 (`designedFitR2`, `jointLayoutR2`, `jointSlabsR2`, `jointPushR2`)**: T1–T3 and `a2_on_jointR2` are officially built (exit 0), independently audited, non-vacuous at index 0, and recover the R1 layout by `rfl`.

### Next steps to close A3 on R2
1. **Finish short-slab packaging (fast)**: split `t4/dev/probe/H2NSlabSupplyR2.lean`'s monolithic `ballSlab_collarData_exists` into 3 short helper lemmas (`ballSlab_U_mid_open`, `ballSlab_partition`, `ballSlab_bands`) so typechecking completes in ~15 s instead of timing out, then probe and officially build `H2NSlabSupplyR2` and `H2NSlabRolesR2`. That immediately discharges all short slabs at every role and index (including index 0) and gives the compiled `a3_on_jointR2_of_chambers` reduction.
2. **Build pushed raw-chamber layers**: probe and build `H2NChamberPieceR2` and `H2NChamberBevelR2`, then construct the chamber-level smooth height `h = ρ_L / (ρ_L + ρ_U)` (agreeing with `bevelHeight` on both bevel boxes), glued vertical field `V` (agreeing with `bevelVertField` on both bevel side bands and compactly supported in `freeBand O i`), complete flow bands via `nativeFlowFamily_exists`, and the three `CollaredFace`s on `yChamber O i` and `qChamber O i` to close `JointMarkSupply (jointLayoutR2 O B X)` and `A3Target` via `a3_from_jointMarkSupply`.

### Out-of-scope follow-ups
- B1, B2 (R3b/R3c), B3, C1 (and reconciliation of `c1WindowsR31` with `canonicalWindows`), and Diagram 10.6 labels remain out of scope for this lane.
