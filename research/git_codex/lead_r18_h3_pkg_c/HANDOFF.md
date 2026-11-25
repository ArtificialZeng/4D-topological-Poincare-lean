# HANDOFF — `LEAD-R18-C` (B-active MODEL package of `R5F`)

> **HONESTY LABEL**: This is a **MODEL** in `ModelFour` (`ℝ × ModelFour`). It shows that the contract `R5F` (`H3SceneR5F`, `MiddleR5F`, `PassR5F`, `TowersR5F`, `PackageR5F`, `ActivePackageR5F`) is not contradictory on a B-active configuration. It is **NOT** the anchored H2/H3 object (`W U`), closes **no** leaf of H3 (`open leaves: 12 → 12`), and `poincare_4d_topological` remains **INCOMPLETE**.

## 1. Gate Roots (`PROVED`)

All brief gate-root targets `T1`, `T2`, and `T3` are **PROVED** (unconditional closed terms/theorems, official build `exit_code = 0`, frozen signatures verified verbatim in `dev/probe/AuditModelR18.lean`, run `014-AuditModelR18` `exit=0`):

- **T1** — `PROVED`:
  - `Poincare4D.H3Y.activePackageR5F_inhabited : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S`
    - Module: `source/H3YModelPackageR5F.lean` (294 lines)
    - Receipt: `build/H3YModelPackageR5F-001.json` (`exit_code = 0`)
- **T2** — `PROVED` (closed terms with no hypotheses):
  - `Poincare4D.H3Y.bActiveModelSceneR5F : Poincare4D.H3Y.H3SceneR5F`
    - Module: `source/H3YModelMiddleR5F.lean` (288 lines)
    - Receipt: `build/H3YModelMiddleR5F-001.json` (`exit_code = 0`)
  - `Poincare4D.H3Y.bActiveModelPackageR5F : Poincare4D.H3Y.PackageR5F Poincare4D.H3Y.bActiveModelSceneR5F`
    - Module: `source/H3YModelPackageR5F.lean` (294 lines)
    - Receipt: `build/H3YModelPackageR5F-001.json` (`exit_code = 0`)
  - `Poincare4D.H3Y.bActiveModel_is_active : Poincare4D.H3Y.ActivePackageR5F Poincare4D.H3Y.bActiveModelSceneR5F`
    - Module: `source/H3YModelPackageR5F.lean` (294 lines)
    - Receipt: `build/H3YModelPackageR5F-001.json` (`exit_code = 0`)
- **T3** — `PROVED` (10-conjunct non-degeneracy / obstruction-free theorem with the exact frozen statement of the brief):
  - `Poincare4D.H3Y.bActiveModel_obstruction_free`
    - Module: `source/H3YModelPackageR5F.lean` (294 lines)
    - Receipt: `build/H3YModelPackageR5F-001.json` (`exit_code = 0`)

### Complete Module Chain in `source/` (12 / 12 Officially Built, `exit_code = 0`, SHA-256 Verified)

| # | Module | Lines | Official Receipt (`exit_code = 0`) | Leg | Key Exports |
|---|--------|------:|------------------------------------|-----|-------------|
| 1 | `H3YModelNegHelper` | 218 | `build/H3YModelNegHelper-001.json` | Leg 1 | `Kmodel`, `Mtop_simplyConnected`, `Wtop_simplyConnected`, `ContractibleSet` |
| 2 | `H3YModelNegHalf` | 222 | `build/H3YModelNegHalf-001.json` | Leg 1 | `halfAnnulus`, `halfBase_mem`, `halfHmap` |
| 3 | `H3YModelNegDomains` | 166 | `build/H3YModelNegDomains-001.json` | Leg 1 | `complexHalfAnnulusP`, `cHalfBaseP_mem`, `cHalfHmapP` |
| 4 | `H3YModelNegLift` | 69 | `build/H3YModelNegLift-001.json` | Leg 1 | `mk4`, `Bbox`, `Qx2`, `Qx3`, `Qquad`, convexity helpers |
| 5 | `H3YModelNegligible` | 107 | `build/H3YModelNegligible-001.json` | Leg 1 | `P_ni`, `P_dp`, `P_ci`, `P_cr`, `P_cl`, `P_ca`, `cToR2`, `mulIHomeo` |
| 6 | `H3YModelNegChain` | 38 | `build/H3YModelNegChain-001.json` | Leg 1 | `homeoCM`, `mB2`, `mB3`, `mX2`, `mX3`, `mBcount`, `exchEquiv`, `mBHeight`, `mXHeight` |
| 7 | `H3YModelLift` | 29 | `build/H3YModelLift-001.json` | Leg 1 | `lvlGen`, `lvlGen_pathConnected` |
| 8 | `H3YModelBMono` | 284 | `build/H3YModelBMono-001.json` | Cont 1 | `liftOpen`, `simplyConnected_liftOpen`, `modelFour_simplyConnected`, `modelM2Sphere` |
| 9 | `H3YModelBStage` | 290 | `build/H3YModelBStage-001.json` | Cont 1 | `step_B`, `step_x2`, `step_x3`, `modelM2_compl_simplyConnected`, `modelM2_negligible` |
| 10 | `H3YModelBCompl` | 295 | `build/H3YModelBCompl-001.json` | Cont 1 | `Pshad`, `WA`–`Wfinal`, `Wfinal_simplyConnected` (25-set SvK union) |
| 11 | `H3YModelMiddleR5F` | 288 | `build/H3YModelMiddleR5F-001.json` | Cont 1 | `Wfinal_eq_Kcompl`, `modelB_negligible`, `modelFraming_mapHomeo`, `bActiveModelSceneR5F` |
| 12 | `H3YModelPackageR5F` | 294 | `build/H3YModelPackageR5F-001.json` | Cont 1 | `bActiveModelPackageR5F`, `bActiveModel_is_active`, `activePackageR5F_inhabited`, `bActiveModel_obstruction_free` |

## 2. Non-Vacuity Labels & Producers

- **MODEL status**: Every declaration in this scope is a **MODEL** witness on `Amb := ℝ × ModelFour` (`bActiveModelSceneR5F`), NOT on the anchored H2/H3 manifold `W U`.
- **Inhabitant producer**: `Poincare4D.H3Y.bActiveModelSceneR5F` (`H3YModelMiddleR5F`) paired with `Poincare4D.H3Y.bActiveModelPackageR5F` and `Poincare4D.H3Y.bActiveModel_is_active` (`H3YModelPackageR5F`) produces `Poincare4D.H3Y.activePackageR5F_inhabited`.
- **Non-degeneracy / obstruction-free producer**: `Poincare4D.H3Y.bActiveModel_obstruction_free` (`H3YModelPackageR5F`) proves simultaneously on the same closed `bActiveModelSceneR5F` and `bActiveModelPackageR5F`:
  1. `5 ≤ slabCount` (`slabCount = 6`);
  2. active B stage (`0 < Bcount 1`, with `Bcount 1 = 1`);
  3. path-connected `Xmiddle i` for every `i`;
  4. distinct Whitney intersection hits `(Bpair 1 0).first ≠ (Bpair 1 0).second`;
  5. constant normalized characteristic heights `charBHeight i x = Bcut1 i` and `charXHeight i x = Xcut1 i` (Point 1);
  6. bijective `unverifiedMap i` via `IdentOnR5F` and `excision`;
  7. `RelativeGaugeExtension` for both `minusSourceFraming` and `minusTargetFraming` via vanishing linking/framing defect (`defect = 0`, Point 2);
  8. Row 10 `frame_in_tower` containment `range (BminusCollar i j).frame ⊆ BminusCarrier i j`.

## 3. `REDUCED` Results

- None (all brief targets are unconditionally `PROVED`).

## 4. `REFUTED` Statements

- None. `H3YSceneR5F`, `H3YStatementsR5F`, and `H3YChecksR5F` were left completely untouched and are proved consistent on a non-degenerate B-active configuration.

## 5. `NOT BUILT` Material & Hygiene Audit

- **Unbuilt modules in `source/`**: **None** (12 of 12 modules in `source/` have official `exit_code = 0` receipts matching current SHA-256 hashes, zero forbidden tokens, and ≤ 295 lines each).
- **Hygiene & kernel audit** (`dev/probe/AuditModelR18.lean`, archived at `dev/probe/runs/014-AuditModelR18/log.txt`, `exit=0`):
  - Imported all 12 built scope modules together with `H3YPortR5F` under `environment/environment.json` with zero name or instance clashes.
  - Verified all 498 owned constants across the 12 modules and all 48,554 constants in their transitive kernel closure: **zero** axioms, **zero** `unsafe`/`partial`/`implemented_by` flags, and **zero** `_unsafe_rec` recursion companions.
  - `#print axioms` on `activePackageR5F_inhabited`, `bActiveModelSceneR5F`, `bActiveModelPackageR5F`, `bActiveModel_is_active`, and `bActiveModel_obstruction_free`: each uses only `[propext, Classical.choice, Quot.sound]`.

## 6. Next Steps & What the Lead Must Decide

- **What the lead must decide**: `R5F` (`H3YSceneR5F` / `H3YStatementsR5F` / `H3YChecksR5F`) now has a verified, obstruction-free B-active `ActivePackageR5F` inhabitant (`T1`–`T3`). After comparing with the paired session, the lead can freeze the `R5F` H3 statements and open bounded dispatch on the 12 anchored H3 leaf groups (`open leaves: 12 → 12`).
