# HANDOFF — LEAD-R18-B (`lead_r18_h2_a3_n`): H2 leaf A3 closed on canonical layout R2

- **Verdict**: `CLOSED` (open leaves for this brief: 3 → 0; H2 frame leaf A3 closed unconditionally on `jointLayoutR2 O B X`).
- **Canonical witness**: `jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X` over `designedFitR2` (`H2NA2R2`), and the two pushed raw chambers `yChamber O i`, `qChamber O i` (`H2NChamberPieceR2`). Zero hypotheses beyond `O`, `B`, `X` (and `O`, `i` for T1, T2).
- **Kernel & receipt audit**: `dev/probe/AuditA3R2.lean` (`dev/probe/runs/011-AuditA3R2`, exit 0, 502s, peak RSS 4.82 GB) imports all 5 owned modules simultaneously under `environment/environment.json`, verifies the exact frozen types of T1–T3, prints `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` for all three gate roots, and walks all 27 owned constants (including private declarations) plus the full 61,869-constant transitive closure: `AUDIT_OK modules=5 owned=27 closure=61869 axioms=#[propext, Quot.sound, Classical.choice]`, with zero `_unsafe_rec`, zero `isUnsafe`, zero `isPartial`, zero `implemented_by`, zero worker axioms, and zero forbidden tokens. Every file in `source/` is ≤ 300 lines (226–296) with a matching exit-0 `-001.json` receipt and verified `source_sha256` / `source_sha256_after`.

---

## 1. GATE ROOTS (PROVED, official build exit 0)

| Target | Fully qualified name | Module | Receipt (`build/`) | SHA-256 prefix | Class |
|---|---|---|---|---|---|
| T1 | `Poincare4D.H2N.yChamber_collarData_exists` | `H2NA3R2` | `H2NA3R2-001.json` | `665d67aa0e0a` | PROVED |
| T2 | `Poincare4D.H2N.qChamber_collarData_exists` | `H2NA3R2` | `H2NA3R2-001.json` | `665d67aa0e0a` | PROVED |
| T3 | `Poincare4D.H2N.a3_on_jointR2` | `H2NA3R2` | `H2NA3R2-001.json` | `665d67aa0e0a` | PROVED |

### All 5 official modules in `source/` (every module built on attempt `-001`, ≤ 300 lines)

| # | Module | Lines | Receipt (`build/`) | SHA-256 prefix | Exported role |
|---|---|---|---|---|---|
| 1 | `H2NFlowHelpersR2` | 248 | `H2NFlowHelpersR2-001.json` | `babd846b0ed4` | `nativeFlow_continuous`, `path_stays_in_closed`, `ray_stay`, `pos_margin_on`, `mem_closure_sublevel`, `bevelVertField_eq_zero_of_sum`, `stay_in_component`, `side_tube` |
| 2 | `H2NChamberFlowStayR2` | 226 | `H2NChamberFlowStayR2-001.json` | `337914a1250a` | `chamber_side_flow_stays`, `chamber_low_flow_stays`, `chamber_high_flow_stays` |
| 3 | `H2NChamberBandsR2` | 276 | `H2NChamberBandsR2-001.json` | `7a5fd3bf36bd` | `chamber_protectedBands_exists` (`A3ProtectedBands C.germ`) |
| 4 | `H2NChamberSideCollarR2` | 296 | `H2NChamberSideCollarR2-001.json` | `a323db117c6f` | `chamber_side_collar` (glued `bevelSideField` + `log(S/r)` inward side collar) |
| 5 | `H2NA3R2` | 264 | `H2NA3R2-001.json` | `665d67aa0e0a` | `chamber_lower_collar`, `chamber_upper_collar`, `chamber_collarData_exists`, **T1**, **T2**, **T3** |

---

## 2. Non-vacuity (every `i : ℕ`, index 0 on `Q⁺` explicitly covered)

- **T1 (`yChamber_collarData_exists O i`)** — **NON-VACUOUS** for every `i : ℕ` (including `0`):
  - Input producer: `yChamber_flowData O i` (`H2NChamberGermR2`), `yChamber_hasMarkChart O i` (`H2NChamberFaceChartsR2`), `yChamber_frontier O i` (`H2NChamberPieceR2`), `ySpec_upperCut_pos O i` (`H2NChamberLocalR2`), `ySpec_bevel_cross O i` (`H2NChamberBevelR2`).
  - Face non-emptiness: `chamber_side_nonempty O i (ySpec O i) (ySpec_upperCut_pos O i)` (`H2NChamberFaceChartsR2`) and `a3_marked_residents` (`A3RProtectedBands`) inhabit `side`, `lower`, and `upper` for every `i`.
- **T2 (`qChamber_collarData_exists O i`)** — **NON-VACUOUS** for every `i : ℕ`, **including index `0` on `Q⁺`**:
  - Accepted facts covering index `0` on `Q⁺` (the case that was empty on the old layout):
    1. `Poincare4D.H2N.qChamber_zero_bevel_nonempty O` (`H2NChamberBevelR2`): explicitly exhibits inhabited points of `(qChamber O 0).side ∩ (qChamber O 0).lower`, `(qChamber O 0).side ∩ (qChamber O 0).upper`, and `(qChamber O 0).side \ ((qChamber O 0).lower ∪ (qChamber O 0).upper)` inside `(chosenBox O 0 (false, .middle) (joint_zero_middle_positive O)).localBox.region` (using `joint_zero_middle_positive`, `joint_zero_middle_cross`, `first_zero_of_e1R2`).
    2. `Poincare4D.H2N.qSpec_lowerCut_pos O 0` and `Poincare4D.H2N.qSpec_upperCut_pos O 0` (`H2NChamberLocalR2`): both bevel cuts of `qChamber O 0` are strictly positive.
    3. `Poincare4D.H2N.chamber_side_nonempty O 0 (qSpec O 0) (qSpec_upperCut_pos O 0)` (`H2NChamberFaceChartsR2`) + `a3_marked_residents` (`A3RProtectedBands`): inhabit `side`, `lower`, and `upper` for every `i : ℕ` including `0`.
    4. `Poincare4D.H2N.qChamber_flowData O 0` (`H2NChamberGermR2`) and `qChamber_hasMarkChart O 0` (`H2NChamberFaceChartsR2`): supply the full `ChamberFlowData` and 5D cornered-piece atlas at `i = 0`.
- **T3 (`a3_on_jointR2 O B X`)** — **NON-VACUOUS** for every `i : ℕ` (including `0`):
  - Assembled via `a3_on_jointR2_of_chambers O B X (yChamber_collarData_exists O) (qChamber_collarData_exists O)` (`H2NSlabRolesR2`), combining T1, T2 with the accepted short-slab collar & interior-seed producers `ySlabMarksR2_collarData_exists O i` and `qSlabMarksR2_collarData_exists O i` (`H2NSlabRolesR2`, built over `slabTriadR2_collarData_exists` / `ballSlab_collarData_exists` in `H2NSlabSupplyR2`, discharging index `0` on `Q⁺` short slabs unconditionally).
  - Both `AdmissibleInputR3` witnesses and interior off-collar seeds `(A.Y i).seed`, `(A.Q i).seed` are explicitly inhabited for every `i : ℕ`.

---

## 3. REDUCED

None. T1, T2, and T3 are all proved unconditionally with zero extra hypotheses.

## 4. REFUTED

None. Note on the unreviewed draft `t5/dev/probe/H2NA3R2.lean`: its `a3_on_jointR2` stated an existential over `(YR, QR)` rather than the stronger `∃ A : JointMarkSupply (jointLayoutR2 O B X), ...` conclusion of `a3_on_jointR2_of_chambers`; our `source/H2NA3R2.lean` proves the exact frozen gate type of T3 directly via `a3_on_jointR2_of_chambers`.

## 5. NOT BUILT

- `dev/probe/LeadImport.lean`, `dev/probe/AllCheck.lean`, `dev/probe/AuditA3R2.lean`, and pre-staging copies `dev/probe/H2N*.lean` (probe-only material; `source/` contains only the 5 official exit-0 modules above).

## 6. Next steps and lead decisions

- **Lead decision**: accept and adopt the 5 modules of `lead_r18_h2_a3_n` (`H2NFlowHelpersR2`, `H2NChamberFlowStayR2`, `H2NChamberBandsR2`, `H2NChamberSideCollarR2`, `H2NA3R2`), closing leaf A3 on the canonical layout R2.
- **Next H2 rows (B1 and B2)**: see `FOR_B1_B2.md` (29 lines) in this scope for the exact R2 and A3 constants consumed by `B1TargetR2` and `B2Target` / `b2R3b_of_leaves`.
