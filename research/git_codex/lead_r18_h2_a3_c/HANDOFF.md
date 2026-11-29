# HANDOFF — LEAD-R18-B (`lead_r18_h2_a3_c`)

Status: **CLOSED** — H2 leaf A3 (`a3_on_jointR2`) and both chamber collar supplies (`yChamber_collarData_exists`, `qChamber_collarData_exists`) are unconditionally proved on the canonical R2 layout `jointLayoutR2 O B X` for every index `i : ℕ` (`0` included), with official `exit_code=0` receipts on the first build of every module in `source/`.

## 1. GATE ROOTS (ALL PROVED)

Context: `{P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}`.

- **T1 — PROVED**: `Poincare4D.H2N.yChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) : Nonempty (ComponentCollarData (yChamber O i))`
  - Module: `H2NA3R2` (`source/H2NA3R2.lean`), Receipt: `build/H2NA3R2-001.json` (`exit_code=0`).
- **T2 — PROVED**: `Poincare4D.H2N.qChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) : Nonempty (ComponentCollarData (qChamber O i))`
  - Module: `H2NA3R2` (`source/H2NA3R2.lean`), Receipt: `build/H2NA3R2-001.json` (`exit_code=0`).
- **T3 — PROVED**: `Poincare4D.H2N.a3_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)` (exact conclusion of accepted `a3_on_jointR2_of_chambers`, witnessed by `Poincare4D.H2N.jointMarkSupplyR2 O B X : JointMarkSupply (jointLayoutR2 O B X)`)
  - Module: `H2NA3R2` (`source/H2NA3R2.lean`), Receipt: `build/H2NA3R2-001.json` (`exit_code=0`).

### Owned Modules in `source/` (all ≤ 300 lines, 1 official build each, all `exit_code=0`)

| Module | Lines | `source_sha256` | Receipt (`exit_code=0`) | `olean_sha256` |
|---|---:|---|---|---|
| `H2NChamberFlowHelpersR2` | 194 | `82aa6e5c31f097a9742c93344ef0856d53220a8fe150fb4b86df8fc28cf3014f` | `build/H2NChamberFlowHelpersR2-001.json` | `f3459919b5b5b27989a1418fff483619e81aa2f648b5d7a45e849dc9e412fd97` |
| `H2NChamberFlowStayR2` | 243 | `e632178f239060be848a2d211aeeb197052c578dc63a641d778e28b032d68198` | `build/H2NChamberFlowStayR2-001.json` | `e4cd9c2cb6f3ca2c5f76bd7ed01811ec06fd6d282d808320aed56f560c237a48` |
| `H2NChamberBandsR2` | 284 | `7d7447565cd5dbf23ade0b2d359aaff31abcaf0d8e672318014c2aa7ebc96cfe` | `build/H2NChamberBandsR2-001.json` | `8c2ac7edd762d56896a27559d364fdb7799887f84f1a170a0acad2698f81977a` |
| `H2NChamberSideCollarR2` | 300 | `a7b54c79511cde661bc5eb129602787d8131205d01858486ea5fd5dfc484b188` | `build/H2NChamberSideCollarR2-001.json` | `d8b1fda0762c23d3631a729da9ceb568b0cfb3a249400cc2ffd23868c7e4cc72` |
| `H2NA3R2` | 269 | `41ac0cc2a0ae1dc9fb0cb60ea9f06f8cf9958aa4ffd7eaaaf8652713d09a8681` | `build/H2NA3R2-001.json` | `ae4c44a1651ae60c5b6764710a05190a46e7e5b8b25a76210ff0263533d8ea2a` |

- **Gate & Axiom Audit (`dev/probe/AuditR18A3.lean`, run `021-AuditR18A3`, `exit=0`)**:
  - `Meta.isDefEq` verified exact frozen types of `yChamber_collarData_exists`, `qChamber_collarData_exists`, and `a3_on_jointR2`.
  - Direct audit of all 26 owned constants across the 5 modules: zero axioms, zero `isUnsafe`, zero `isPartial`, zero `implemented_by`, zero `_unsafe_rec`.
  - Transitive closure audit across all 64,277 constants + `#print axioms` on T1, T2, T3: `[propext, Classical.choice, Quot.sound]` only, nothing unsafe.

## 2. NON-VACUITY & PRODUCERS (All Indices `i : ℕ`, Index `0` on `Q⁺` Included)

- **NON-VACUOUS** on the actual canonical witness: `seed : OriginalRealization U` is inhabited by upstream realization producers, `O : AnchoredOutput seed` is inhabited by H1 frontier anchored realization (`anchored_output_exists`), and `B, X : ℕ → RelTriad U` are arbitrary chunk-indexed `RelTriad U` families (actually supplied by the R2 layout).
- **Compiled non-vacuity witness (`chambers_and_a3_nonvacuous_all_i` in `dev/probe/AuditR18A3.lean`)**: proves for every `i : ℕ` (`i = 0` included) that `(yChamber O i)` and `(qChamber O i)` have nonempty `carrier`, `lower`, `upper`, and `side`, that `((qChamber O 0).side \ ((qChamber O 0).lower ∪ (qChamber O 0).upper)).Nonempty`, and that `((jointMarkSupplyR2 O B X).Y 0).seed` and `((jointMarkSupplyR2 O B X).Q 0).seed` lie strictly inside `interior ((jointLayoutR2 O B X).Yplus 0).carrier \ closure N` and `interior ((jointLayoutR2 O B X).Qplus 0).carrier \ closure N`.
- **Accepted facts covering index `0` on `Q⁺`** (the case that was empty on the old layout):
  1. `Poincare4D.H2N.designedFitR2_zero_no_extra` (`H2NFitR2`): `(designedFitR2 O 0).bottomExtra = none`, certifying single-ball `yAway` and positive-clearance `qAway`/`qToward` short slabs at `i = 0` (`slabTriadR2_collarData_exists`, `qSlabMarksR2_collarData_exists` in `H2NSlabRolesR2`), which supplies the interior half-height off-collar seed `((jointMarkSupplyR2 O B X).Q 0).seed` in `qAway`.
  2. `first_zero_of_e1R2 (canonical_selection O)` + `qSpec_lowerCut_pos O 0` (`0 < cutIndex O 0 .middle`) + `qSpec_upperCut_pos O 0` (`0 < cutIndex O 0 .finish`) (`H2NChamberLocalR2`) + `joint_zero_middle_positive O`, `joint_zero_middle_cross O`, and `qSpec_bevel_cross O 0` (`H2NChamberBevelR2`).
  3. `Poincare4D.H2N.qChamber_zero_bevel_nonempty` (`H2NChamberBevelR2`): explicitly exhibits points of `(qChamber O 0).side` at `height = 0` (`lower`), `height = 1` (`upper`), and `height = 1/2` (`side \ (lower ∪ upper)`).
  4. `Poincare4D.H2N.chamber_side_nonempty` (`H2NChamberFaceChartsR2`) + `a3_marked_residents`: inhabits all faces of `yChamber O i` and `qChamber O i` for all `i : ℕ`.

## 3. REDUCED

None. All three targets T1, T2, T3 are unconditionally proved.

## 4. REFUTED

- **Frozen statements**: None.
- **Unprobed draft signature (`t5/dev/probe/H2NA3R2.lean`)**: wrote `∃ YR QR, ...` instead of `∃ A : JointMarkSupply (jointLayoutR2 O B X), ...` (type-mismatched against both frozen T3 and `a3_from_jointMarkSupply`); repaired to exact frozen T3 in `source/H2NA3R2.lean` (see `TRUTH.md`).

## 5. NOT BUILT

None.

## 6. NEXT STEPS & LEAD DECISIONS

1. **Lead acceptance**: accept the 5 modules of `lead_r18_h2_a3_c` (`H2NChamberFlowHelpersR2`, `H2NChamberFlowStayR2`, `H2NChamberBandsR2`, `H2NChamberSideCollarR2`, `H2NA3R2`) into the H2 R2 gate set, closing H2 leaf A3 (`1 → 0`).
2. **Dispatch Rows B1 and B2 (R3c)** against `jointLayoutR2 O B X` and `jointMarkSupplyR2 O B X` using the exact constant inventory in `FOR_B1_B2.md`.
