# HANDOFF.md — LEAD-R18-C (`Poincare4D.H3Y` / `Poincare4D.H3Y.Model`)

**HONESTY LABEL**: This is a **MODEL** in `ModelFour`. It shows that the contract R5F is not contradictory on a B-active configuration. It is **NOT** the anchored H2/H3 object and closes **no leaf of H3** (`poincare_4d_topological` remains INCOMPLETE; open H3 leaves: `12 → 12`).

- Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_r18_h3_pkg_n`
- Status: **CLOSED — all 10 MODEL modules officially built with `exit_code=0` and verified by `dev/probe/AuditR5FModel.lean` (`run=020-AuditR5FModel`, `exit=0`, `owned=465, closure=48423`, std3, zero `_unsafe_rec`).**
- Frozen statements (`H3YSceneR5F`, `H3YStatementsR5F`, `H3YChecksR5F`): untouched.

## 1. Gate Roots & Officially Built Modules

### Brief Gate Roots (T1–T3 — ALL PROVED, closed terms, no hypotheses, std3)
- **T1**: `Poincare4D.H3Y.activePackageR5F_inhabited : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S`
  - Module: `H3YModelPackageR5F`, receipt: `build/H3YModelPackageR5F-001.json` (`exit_code=0`).
- **T2**:
  - `Poincare4D.H3Y.Model.bActiveModelSceneR5F : Poincare4D.H3Y.H3SceneR5F` — module `H3YModelLift`, receipt `build/H3YModelLift-001.json` (`exit_code=0`).
  - `Poincare4D.H3Y.bActiveModelPackageR5F : Poincare4D.H3Y.PackageR5F Poincare4D.H3Y.Model.bActiveModelSceneR5F` — module `H3YModelPackageR5F`, receipt `build/H3YModelPackageR5F-001.json` (`exit_code=0`).
  - `Poincare4D.H3Y.bActiveModel_is_active : Poincare4D.H3Y.ActivePackageR5F Poincare4D.H3Y.Model.bActiveModelSceneR5F` — module `H3YModelPackageR5F`, receipt `build/H3YModelPackageR5F-001.json` (`exit_code=0`).
- **T3**: `Poincare4D.H3Y.bActiveModel_obstruction_free` (exact 10-conjunct statement from the brief)
  - Module: `H3YModelPackageR5F`, receipt: `build/H3YModelPackageR5F-001.json` (`exit_code=0`).

### All Officially Built Modules (10/10, ALL `exit_code=0`, ≤ 299 lines, std3, zero `_unsafe_rec`)

| Module | Lines | Official receipt | Source SHA-256 (prefix) | Role |
|---|---:|---|---|---|
| `H3YModelNegHelper` | 296 | `build/H3YModelNegHelper-001.json` | `709447cf5bbe5500` | `Mtop_simplyConnected`, `Wtop_simplyConnected`, `simplyConnected_liftOpen`, `addLift_step` |
| `H3YModelNegDomains` | 296 | `build/H3YModelNegDomains-002.json` | `1bccf9649d7d0319` | `contractible_halfAnnulus`, `contractible_complexHalfAnnulus` (`-001` timed out under load, retried once unchanged) |
| `H3YModelNegligible` | 294 | `build/H3YModelNegligible-001.json` | `e7ea2c2c90e0d256` | `modelFour_simplyConnected`, `join_Mtop_B`, `join_Wtop_x2` |
| `H3YModelNegChain` | 298 | `build/H3YModelNegChain-001.json` | `bf368d7a515834e7` | `join_Wtop_x3`, `step_B`, `step_x2`, `step_x3`, `modelM2Sphere`, `modelM2_compl_simplyConnected`, `modelM2_negligible` |
| `H3YModelBMono` | 267 | `build/H3YModelBMono-001.json` | `a24e5ac86428dd36` | Monotonicity and convexity helpers for 25-set complement cover (`mu_le_half_bounds_mk`) |
| `H3YModelBStage` | 271 | `build/H3YModelBStage-001.json` | `6234a7f5157a03e1` | 25-set Seifert–van Kampen chain culminating in `Wfinal_simplyConnected` |
| `H3YModelBCompl` | 181 | `build/H3YModelBCompl-001.json` | `23785012d5349f9b` | `Wfinal_eq_Kcompl`, `modelFour_compl_simplyConnected`, `modelB_negligible` |
| `H3YModelLift` | 299 | `build/H3YModelLift-001.json` | `49b3a195dd3c3f78` | `simplyConnected_homeo`, `pi1Negligible_homeo`, `modelFraming_mapHomeo_defect_zero`, `modelShadow_injective`, `bActiveModelSceneR5F` (T2 scene) |
| `H3YModelMiddleR5F` | 296 | `build/H3YModelMiddleR5F-001.json` | `1349cdb3d9899a89` | `bActiveModelMiddleR5F : MiddleR5F bActiveModelSceneR5F` |
| `H3YModelPackageR5F` | 129 | `build/H3YModelPackageR5F-001.json` | `3007997921a2cd90` | `bActiveModelPassR5F`, `bActiveModelTowersR5F`, T1 (`activePackageR5F_inhabited`), T2 (`bActiveModelPackageR5F`, `bActiveModel_is_active`), T3 (`bActiveModel_obstruction_free`) |

### Audits & Verification Probes
- **Import probe**: `dev/probe/LeadImport.lean` (`run=002-LeadImport`, `exit=0`, `secs=448`).
- **Full 10-module audit probe**: `dev/probe/AuditR5FModel.lean` (`run=020-AuditR5FModel`, `exit=0`, `secs=226`, `peak_rss_kb=5255424`):
  - Imports all 10 modules together via `H3YModelPackageR5F`;
  - Type-checks T1, T2 (`bActiveModelSceneR5F`, `bActiveModelPackageR5F`, `bActiveModel_is_active`), and T3 (`bActiveModel_obstruction_free`) against the exact types of the brief;
  - Constant walk over all 465 owned declarations (`owned=465, closure=48423`): zero `axiom`/`unsafe`/`partial`/`implemented_by`/`_unsafe_rec`;
  - Transitive kernel dependency closure of T1–T3 ⊆ `{propext, Classical.choice, Quot.sound}`;
  - `#print axioms` of all five roots is strictly `[propext, Classical.choice, Quot.sound]`.
- **Receipt & hygiene check**: all 10 modules in `source/` have latest official `build/<Mod>-*.json` with `exit_code=0`, matching SHA-256, `.olean` in `objects/`, ≤ 299 lines, and zero forbidden tokens.

## 2. Non-Vacuity Accounting & Producers

All three gate roots (T1, T2, T3) are **unconditional closed terms** with zero hypotheses, explicitly certified non-degenerate by T3 (`bActiveModel_obstruction_free`):
- **T1 (`activePackageR5F_inhabited`)** — PROVED, unconditional; producer: `⟨bActiveModelSceneR5F, bActiveModel_is_active⟩` (`H3YModelPackageR5F`).
- **T2 (`bActiveModelSceneR5F`, `bActiveModelPackageR5F`, `bActiveModel_is_active`)** — PROVED, unconditional closed MODEL terms in `ℝ × ModelFour`; producer: `H3YModelLift` + `H3YModelMiddleR5F` + `H3YModelPackageR5F`.
- **T3 (`bActiveModel_obstruction_free`)** — PROVED, unconditional conjunction of all 10 positive non-degeneracy witnesses (`slabCount = 6 ≥ 5`, `Bcount 1 = 1 > 0`, `∀ i, PathConnectedSpace (Xmiddle i)`, distinct opposite-sign hits `(Bpair 1 0).first ≠ (Bpair 1 0).second`, Point 1 constant heights pinned to `Bcut1`/`Xcut1`, bijective `unverifiedMap`, Point 2 `RelativeGaugeExtension` for both `minusSourceFraming` and `minusTargetFraming`, Row 10 `range (BminusCollar i j).frame ⊆ BminusCarrier i j`).

## 3. REDUCED Results

None. All targets T1–T3 are unconditionally proved.

## 4. REFUTED Statements

None. The R5F contract (`H3SceneR5F` / `PackageR5F` / `ActivePackageR5F`) is consistent on a B-active configuration.

## 5. NOT BUILT Material

None in `source/`. All 10 files in `source/` are officially built with exit-0 receipts matching their current SHA-256. Helper probes and batching scripts sit in `dev/` (`dev/probe/AuditR5FModel.lean`, `dev/probe/Probe*.lean`, `dev/make_part_probe.py`, `dev/make_all_probe.py`).

## 6. Next Steps & Lead Decisions Required

1. **Lead gate acceptance**: run the lead's acceptance gate on this scope (`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_r18_h3_pkg_n`).
2. **Freeze R5F contract**: since a coherent non-degenerate B-active MODEL inhabitant of `PackageR5F` (`ActivePackageR5F` + `bActiveModel_obstruction_free`) now exists, the lead can freeze `H3YSceneR5F` / `H3YStatementsR5F` / `H3YChecksR5F` and dispatch the 12 anchored H3 leaf groups (this MODEL closes none of those 12 leaves).
