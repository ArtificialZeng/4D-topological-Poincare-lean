# TRUTH — Adversarial Check of Draft Claims & Non-Vacuity (`LEAD-R18-B`)

## 1. Unreviewed Draft Audit (`t5/dev/probe/`)

Before adopting any claim from the three unbuilt drafts left by `t5`, each intermediate and root statement was attacked across boundary/degenerate cases (`i = 0`, `a = b`, `L = 0`, empty `highBand`, corner points `lower ∩ side` and `upper ∩ side`):

1. **`t5/dev/probe/H2NA3R2.lean` — `a3_on_jointR2` statement: FALSE / TYPE-MISMATCHED (repaired to frozen target T3)**
   - **What failed**: The draft wrote `∃ (YR : ∀ i, RoundedInput ...) (QR : ∀ i, RoundedInput ...), A3Target ... ∧ ... ∃ p, p ∈ ...` instead of the frozen target `∃ A : JointMarkSupply (jointLayoutR2 O B X), ...` (the exact conclusion of `a3_on_jointR2_of_chambers`), while supplying a proof term `a3_from_jointMarkSupply (jointMarkSupplyR2 O B X)` whose type is the `JointMarkSupply` conjunction. Neither the statement matched T3 nor did the proof term inhabit that existential type.
   - **Resolution**: Replaced with the exact frozen T3 statement (`∃ A : JointMarkSupply (jointLayoutR2 O B X), ...`), proved directly by `⟨jointMarkSupplyR2 O B X, a3_from_jointMarkSupply (jointMarkSupplyR2 O B X)⟩`.

2. **`t5/dev/probe/H2NChamberBandsR2.lean` — flow invariance & protected bands: SURVIVES mathematically (split into 3 modules ≤ 300 lines, 27 tactic/elaboration bugs fixed)**
   - **`path_stays_in_closed` at `a = b` (`T = 0` on `M.lower` / `M.upper`)**: Tested `a = b`: `Ico a a = ∅`, `hstart : γ a ∈ interior S` gives `γ a ∈ S` directly via `interior_subset hstart`; for `a < b`, right-endpoint closure membership is proved via the explicit sequence `b - (b - a) / (n + 2)` in `closed_mem_right_of_Ico` (avoiding stuck `NeBot` filter metavariables).
   - **`ray_stay` at `L = 0` (`height x = 0` or `height x = 1` on bevel corners)**: `E = {0}`, `T0 = 0 = L`, `hstay_T0` returns `interior_subset (hS_int h0)`.
   - **Index `i = 0` on `yChamber O 0`**: Here `cutIndex O 0 .first = 0` (`¬ 0 < cutIndex O 0 (ySpec O 0).lowerCut`), so `S2 = (rawMotionAt O 0).finish '' (ySpec O 0).highBand.mark.side = ∅` by `chamber_side_in_boxes`. Both `chamber_side_flow_stays` and `hside2_exists` branch on `0 < cutIndex O i S.lowerCut` and set `(side2, Uside2) = (∅, ∅)` cleanly when `cutIndex = 0`, while `0 < cutIndex O 0 .middle` (`ySpec_upperCut_pos O 0`) keeps `S1` nonempty.
   - **Partition equality `closure near ∩ M.carrier = (low ∪ high) ∪ side` at level-set boundaries (`height x = δ`, `1 - δ`, `sum = radius + ε`)**: Verified `mem_closure_sublevel` uses `mark_free_off_physical O i` (`K_bdry ⊆ freeBand O i` is disjoint from `cylinderBoundary U`, so `extChartAt nativeModel x` has interior neighborhood `V`) and strict directional derivative `< 0` along `±C.V_nat x` or `-bevelSideField` to approximate boundary points from strict open sublevels.

3. **`t5/dev/probe/H2NChamberCollarsR2.lean` — `lower`, `upper`, and `side` `CollaredFace`s: SURVIVES mathematically (split into `H2NChamberSideCollarR2` + `H2NA3R2`, API bugs fixed)**
   - **Corner points `a ∈ M.lower ∩ M.side` (resp. `M.upper ∩ M.side`) under end-collar forward flow**: When `a ∈ M.lower ∩ M.side`, `Ψ.flow (t, a) = C.flow.flow (-t, a)` has `-t ∈ [height a - 1, height a] = [-1, 0]` for `t ∈ [0, ε)` (`ε ≤ 1/4 < 1`), so `hside` keeps `Ψ.flow (t, a) ∈ M.side ⊆ M.carrier`. When `a ∈ M.lower \ M.side`, `C.hlow_germ` pushes `Ψ.flow (t1, a)` into `interior M.carrier` for small `t1 > 0`, and `path_stays_in_closed` carries it to `t` because backward invariance of `M.side` prevents hitting `M.side`.
   - **Side collar at `i = 0` on `yChamber O 0`**: When `¬ 0 < cutIndex O i S.lowerCut`, `(D2, K2, ρ2) = (∅, ∅, 0)` and `W2 = 0`, so `ρS = ρ1` and `Wside = bevelSideField B1` on `K1` with zero degenerate-box obligations.

## 2. Index-0 Non-Vacuity (including `Q⁺` at `i = 0`)

- **Why `Q⁺` at `i = 0` is non-vacuous on R2** (contrasting with the old layout where `(0, .first)` was empty):
  1. `Poincare4D.H2N.designedFitR2_zero_no_extra` (`H2NFitR2`): `(designedFitR2 O 0).bottomExtra = none`, giving single-ball `yAway` and positive-clearance `qAway`/`qToward` short slabs at `i = 0` (`slabTriadR2_collarData_exists`, `qSlabMarksR2_collarData_exists` in `H2NSlabRolesR2`), supplying the interior half-height off-collar seed `(A.Q 0).seed`.
  2. `first_zero_of_e1R2 (canonical_selection O)` together with `qSpec_lowerCut_pos O 0` (`0 < cutIndex O 0 .middle`), `qSpec_upperCut_pos O 0` (`0 < cutIndex O 0 .finish`) (`H2NChamberLocalR2`), and `joint_zero_middle_positive O` / `joint_zero_middle_cross O` / `qSpec_bevel_cross O 0` (`H2NChamberBevelR2`).
  3. `Poincare4D.H2N.qChamber_zero_bevel_nonempty` (`H2NChamberBevelR2`): explicitly exhibits points of `(qChamber O 0).side` at `height = 0` (`lower`), `height = 1` (`upper`), and `height = 1/2` (`side \ (lower ∪ upper)`).
  4. `Poincare4D.H2N.chamber_side_nonempty` (`H2NChamberFaceChartsR2`) + `a3_marked_residents`: inhabits `carrier`, `lower`, `upper`, and `side` of both `yChamber O i` and `qChamber O i` for every `i : ℕ` (verified in `dev/probe/AuditR18A3.lean` via `chambers_and_a3_nonvacuous_all_i` and official builds `H2NChamberFlowHelpersR2-001`, `H2NChamberFlowStayR2-001`, `H2NChamberBandsR2-001`, `H2NChamberSideCollarR2-001`, `H2NA3R2-001`).
