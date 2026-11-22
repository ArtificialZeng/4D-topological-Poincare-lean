# HANDOFF — LEAD-R17-H2-FIT continuation 3 (scope `lead_r17_h2_fit/t5`)

- **Verdict**: `REDUCED` (10 new official exit-0 modules in `t5/source/`, all on build `-001`; T1 closed; T2 reduced to the final two layers `H2NChamberBandsR2` + `H2NChamberCollarsR2`; T3 reduced to `H2NA3R2` instantiating the already-proved `a3_on_jointR2_of_chambers`; T4 `FOR_B1_B2.md` deferred to immediately after T3 closes).
- **Canonical layout**: All results are on the adopted R2 layout `jointLayoutR2 O B X` / `jointSlabsR2 O B X` / `jointPushR2 O B X` over `designedFitR2` (zero hypotheses beyond `O`, `B`, `X`).
- **Open rows of the H2 frame touched**: A3 (open; reduced to `ComponentCollarData` on the two pushed raw chambers `yChamber O i` and `qChamber O i`, where `CorneredPiece`, `A3ProductGerm` + complete vertical flow + bevel locks, 4D face atlases for all three faces, and the flow-collar engine are already officially built).
- **Kernel & receipt audit**: `dev/probe/AuditAllT5.lean` (`dev/probe/runs/065-AuditAllT5`, exit 0, 20s) imports all 6 parent + 9 `t4` + 10 `t5` official modules simultaneously. `#print axioms` on all headline terms prints strictly `[propext, Classical.choice, Quot.sound]`. Every `.lean` file in `t5/source/` has a matching exit-0 `-001.json` receipt in `t5/build/` with verified `source_sha256` / `source_sha256_after` and zero forbidden tokens (`sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, `termination_by`, `_unsafe_rec`).

---

## 1. PROVED (10 official exit-0 modules in `t5/source/`, all built on attempt `-001`)

| # | Module | Receipt (`t5/build/`) | SHA-256 prefix | Main exported results |
|---|---|---|---|---|
| 1 | `H2NSlabSupplyR2` | `H2NSlabSupplyR2-001.json` | `845b163cea7b` | `ComponentCollarData.castEq`, `ballSlab_collarData_exists` (`A3ProtectedBands` + interior off-side seed on every `ballSlab O i B`) |
| 2 | `H2NSlabRolesR2` | `H2NSlabRolesR2-001.json` | `e5b341e95d5e` | **T1 CLOSED**: `slabTriadR2_collarData_exists` (all 4 short-slab roles, every `i : ℕ` incl. `0`), `ySlabMarksR2_collarData_exists`, `qSlabMarksR2_collarData_exists`, `jointMarkSupplyR2OfChambers`, `a3_on_jointR2_of_chambers` |
| 3 | `H2NChamberPieceR2` | `H2NChamberPieceR2-001.json` | `961971cf15f8` | `yChamber`, `qChamber`, `yChamber_piece`, `qChamber_piece` (`CorneredPiece` on pushed raw chambers for every `i : ℕ`), `yChamber_frontier`, `qChamber_frontier`, `chamber_lower_upper_disjoint` |
| 4 | `H2NChamberBevelR2` | `H2NChamberBevelR2-001.json` | `d4f7ee6cc697` | `ySpec_bevel_cross`, `qSpec_bevel_cross`, `rawMotionAt_sideBand_read`, `bevelVertField`/`_smooth`/`_derivs`, `bevelSideField`/`_smooth`/`_derivs`, **`qChamber_zero_bevel_nonempty`** (compiled non-vacuity witness for index-0 `Q⁺` bevel) |
| 5 | `H2NChamberFacesR2` | `H2NChamberFacesR2-001.json` | `3584a7267284` | `rawMotionAt_surj`, `rawMotionAt_homeo`, `not_mem_interior_of_zero_surj`, `yChamber_in_freeBand`, `qChamber_in_freeBand`, `yChamber_faces_sub_frontier`, `qChamber_faces_sub_frontier`, `chamber_bevelBox_pre`, `chamber_lowBand_faces` |
| 6 | `H2NFlowCollar` | `H2NFlowCollar-001.json` | `3a87a9564c68` | `shell_contMDiffAt_of_ambient`, 4D `FaceLocalChart` atlas (`faceChartedSpace`, `faceIsManifold`, `faceInclusionSmooth`, `face_contMDiffAt_of_ambient`), `faceLocalChart_of_diffeo`, `faceLocalChart_of_scalar`, `faceLocalChart_of_pair`, `nativeFlowFamily_smooth_tube`, **`collaredFace_of_flow`** |
| 7 | `H2NChamberLocalR2` | `H2NChamberLocalR2-001.json` | `ec62a8dd519d` | `chamber_highBand_faces`, `ySpec_upperCut_pos`, `qSpec_lowerCut_pos`, `qSpec_upperCut_pos`, `chamber_side_in_boxes`, `LocalRegularFace`, `localRegularFace_of_germ`, `yChamber_local_face`, `qChamber_local_face` |
| 8 | `H2NChamberDepthR2` | `H2NChamberDepthR2-001.json` | `88aaf7605c9d` | `nativeFlow_curve_smooth`, `nativeFlow_deriv_const`, `nativeFlow_deriv_linear`, `local_unit_field_of_surj`, `build_face_depth` |
| 9 | `H2NChamberGermR2` | `H2NChamberGermR2-001.json` | `d290d458b0c9` | `actualRidgeBox_region_sub`, `ChamberFlowData` (`A3ProductGerm` + global smooth height `h` + complete vertical flow `Φ` + bevel locks + face germs), `chamberFlowData_exists`, **`yChamber_flowData`**, **`qChamber_flowData`** (for every `i : ℕ` incl. `0`) |
| 10 | `H2NChamberFaceChartsR2` | `H2NChamberFaceChartsR2-001.json` | `43f8f1ac895f` | `nativeFlow_reverse`, `restrictShellChartR2`, `yChamber_hasMarkChart`, `qChamber_hasMarkChart`, `uniformShellCharts`, **`chamber_faceCharts`** (4D `FaceLocalChart` atlases on `lower`, `upper`, `side`), **`chamber_side_nonempty`** |

### Non-vacuity witnesses compiled in `t5/source/`
- `Poincare4D.H2N.qChamber_zero_bevel_nonempty` (`H2NChamberBevelR2.lean`): explicitly exhibits a point `x ∈ (qChamber O 0).side` lying in `(chosenBox O 0 (true, .lower) (qSpec_lowerCut_pos O 0)).localBox.region` with bevel coordinates `(f, g) = (J.radius / 2, J.radius / 2)` and height `1 / 2` — directly confirming non-vacuity of the index-0 `Q⁺` bevel that failed on the old layout.
- `Poincare4D.H2N.chamber_side_nonempty` (`H2NChamberFaceChartsR2.lean`): proves `M.side.Nonempty` for every `i : ℕ` on both `yChamber O i` and `qChamber O i`.

---

## 2. REDUCED (exact remaining obligations to close A3)

By `Poincare4D.H2N.a3_on_jointR2_of_chambers` (`H2NSlabRolesR2.lean`, official exit 0), the full A3 theorem `a3_on_jointR2` on `jointLayoutR2 O B X` is already formally reduced to TWO theorems (one per chamber family, for every `i : ℕ`):

1. `yChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) : Nonempty (ComponentCollarData (yChamber O i))`
2. `qChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) : Nonempty (ComponentCollarData (qChamber O i))`

Within `ComponentCollarData` for `yChamber O i` and `qChamber O i`, the following components are **already PROVED**:
- `piece : CorneredPiece M` (`yChamber_piece`, `qChamber_piece` in `H2NChamberPieceR2`),
- `germ : A3ProductGerm M` + complete vertical flow `Φ` + bevel locks (`yChamber_flowData`, `qChamber_flowData` in `H2NChamberGermR2`),
- `side_nonempty : M.side.Nonempty` (`chamber_side_nonempty` in `H2NChamberFaceChartsR2`),
- 4D `FaceLocalChart` atlases for `lower`, `upper`, `side` and `ShellLocalChart` atlases for `carrier` (`chamber_faceCharts`, `uniformShellCharts` in `H2NChamberFaceChartsR2`),
- Flow-to-collar engine `collaredFace_of_flow` (`H2NFlowCollar`).

Only two sub-constructions remain before instantiating `jointMarkSupplyR2` / `a3_on_jointR2`:
- `Nonempty (A3ProtectedBands C.germ)` from `C : ChamberFlowData O i S hnU` (drafted in `dev/probe/H2NChamberBandsR2.lean`),
- The three `CollaredFace`s (`lower` via `-V_nat`, `upper` via `+V_nat`, `side` via inward bevel-side flow) + off-side interior seed assembled via `collaredFace_of_flow` (drafted in `dev/probe/H2NChamberCollarsR2.lean`).

---

## 3. REFUTED

None. No clause of `JointMarkSupply` or `A3Target` failed on the adopted R2 layout; every certificate of `designedFitR2` sufficed through all 10 built layers including index `0` on `Q⁺`.

---

## 4. NOT BUILT (zero-`sorry` drafts in `t5/dev/probe/`, NOT in `t5/source/`)

All three remaining files are already written with zero `sorry` in `t5/dev/probe/`:
1. `t5/dev/probe/H2NChamberBandsR2.lean` (710 lines): probed once (`runs/061-H2NChamberBandsR2`, 27 routine tactic errors — `Filter.mem_of_superset` vs `.mono`, `continuous_id` coercions in `nativeFlow_continuous`, `bevelHeight`/`bevelVertField` `Bool` simplification, `rcases` typo on line 483 `GL`).
2. `t5/dev/probe/H2NChamberCollarsR2.lean` (602 lines): unprobed (already updated with `actualRidgeBox_region_sub`; calls `collaredFace_of_flow` + `chamber_faceCharts` + `chamber_protectedBands_exists` to produce `yChamber_collarData_exists` and `qChamber_collarData_exists`).
3. `t5/dev/probe/H2NA3R2.lean` (41 lines): unprobed; defines `jointMarkSupplyR2` and proves `a3_on_jointR2` in 1 line via `a3_from_jointMarkSupply (jointMarkSupplyR2 O B X)`.
4. `FOR_B1_B2.md` (T4): deferred until `a3_on_jointR2` has an official exit-0 receipt, per the lane brief order ("T4 — after T3").

Recommended next session sequence (est. 15–25 minutes total): copy `H2NChamberBandsR2.lean`, `H2NChamberCollarsR2.lean`, `H2NA3R2.lean` into a new nested scope, fix the 27 routine tactic issues in `H2NChamberBandsR2`, probe & build the 3 modules, run kernel + SHA-256 audit on `a3_on_jointR2`, and write `FOR_B1_B2.md`.
