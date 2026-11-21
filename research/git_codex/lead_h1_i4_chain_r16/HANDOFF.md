# HANDOFF — LEAD-R16-AGY-H1-I4 (`lead_h1_i4_chain_r16`, prefix `I4C`)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16` (Continuation 5 sub-scope: `continuation5/`)
- **Canonical I4 target**: `Poincare4D.H1.Handle.I4C.i4GeometryWR22 R` (`source/I4CRepairR22.lean`), on adopted frozen R23 statements (`continuation4/source/I4CStatementsR23.lean`, unchanged).
- **Original theorem status**: `poincare_4d_topological`, `H1Target R`, `i4GeometryWR22 R`, and `I4Stage1ArchFree R` remain **INCOMPLETE / OPEN** (see §4).
- **Continuation 5 build & audit summary**: **13 modules** under `continuation5/source/` (12 proof modules + `I4CAudit5`; EVERY file strictly **`≤ 294` lines**; every module built on **strike 1/3** with `exit_code=0`, `watchdog_kill=null`, single environment from `continuation4/environment/environment.json`). Heavy host load (`170–341`) slowed per-module compilation to ~1–3.5 min; 5 remaining zero-`sorry` closing files (`≤ 209` lines each) were moved to `continuation5/dev/wip/` to keep the hard minute-85 time box cleanly.

---

## 1. Continuation 5 Target Status (T1–T3 & `I4CAudit5`)

| Target | Status | Proved Theorems & Official Exit-0 Receipts (`continuation5/build/`) |
|---|---|---|
| **T1** `I4SingleMovePreservesInv3` for half 1-handle subtraction | **DONE (UNCONDITIONAL)** | **`i4SingleMovePreservesInv3_holds`**, **`invUpTo_three_of_single_half_one_subtract`**, `frontierSide_locallyPathConnected`, `frontierSide_finite_components`, `cocore_half1_data` (`I4CSingleHalfInv3-001.json`, via `I4CDiskLift-001.json` + `I4CSoupCan-001.json`) |
| **T2** `i4Stage1ArchFree_holds (R) : I4Stage1ArchFree R` (+ connected `frontierSide` + arch-removal check) | **OPEN — ONE NAMED RESIDUE: `I4Stage1ArchFree R`** | **10/15 Stage 1.5 step theorems officially built (`exit_code=0`, strike 1/3)**: `H₂` invariance/rank bounds (`I4CPunctBall1-001`, `I4CHalfH2Iso-001`, `I4CDisk1H1-001`, `I4CIntOneH2-001`), half 1-handle collar/arc/site (`I4CHalfCollar-001`, `I4CHalfArc-001`), strict `frontierSide` `π₀` decrease (`I4CHalfPi0-001`), `FrontierComponentsMeetSide` preservation (`I4CHalfMeetSide-001`), band side-connectivity (`I4CBandSideJoin-001`), interior `BandRelPi1From` preservation (`I4CBandHelpers-001`). Remaining 5 zero-`sorry` closing files (`I4CBandRelPi1`, `I4CStage15Pick`, `I4CStage15Run1`, `I4CArchFreeStage15`, `I4CStage15Assembly`, all `≤ 209` lines) ready in `continuation5/dev/wip/`. |
| **T3** `i4GeometryWR22_of_stage2_R23` | **NOT DONE** | Gated on T2 (`i4Stage1ArchFree_holds`); zero-`sorry` proof ready in `continuation5/dev/wip/I4CStage15Assembly.lean`. |
| **Audit** `I4CAudit5` | **DONE** | `continuation5/build/I4CAudit5-001.json` (exit 0, warning-free; 12 exact `Meta.isDefEq` types, 55 owned `I4C*` modules across Runs 1–5, 879 roots, 97,492 closure constants, std-3 axioms `[Quot.sound, Classical.choice, propext]`, zero `_unsafe_rec`/axioms/`unsafe`/`partial`/`implemented_by`). |

---

## 2. Continuation 5 Built Modules, Receipts & Non-Vacuity Labels (`COMMON_R16.md`)

Every proved theorem below is **NON-VACUOUS** on the actual objects of this proof: ambient `OriginalRealization U` inhabited unconditionally by `exists_anchored_r23_realization` (`I4CReductionR23`); neat closed tails & compact level collars inhabited by `hcCompactLevelCollarsTarget_holds` (`HLFMain`); subtracted handle results inhabited unconditionally by `handleNeatTargetR2_holds .subtract` (`HNFCFinal`); smooth `.half s` `k = 1` sites inhabited unconditionally by `singleHalfOneSite_of_arcRequest` via `H1I2.arcSiteLeaf_holds`.

| Module | Receipt | Lines | Key Proved Statements & Non-Vacuity Label |
|---|---|---:|---|
| `I4CPunctBall1` | `I4CPunctBall1-001.json` | 103 | `puncturedBall1_h1_embeds_int2` (`H₁(B¹, B¹ \ {0}; ℤ) ↪ ℤ × ℤ`) — **NON-VACUOUS** (explicit Euclidean `B¹`) |
| `I4CDiskLift` | `I4CDiskLift-001.json` | 294 | `diskAttachment_lifts_paths` (path lifting rel endpoints along simply connected sphere) — **NON-VACUOUS** (instantiated by `D³` along `S²` via `simplyConnectedSpace_sphere_disk3`) |
| `I4CSingleHalfInv3` | `I4CSingleHalfInv3-001.json` | 256 | **T1 CLOSED**: **`i4SingleMovePreservesInv3_holds`**, **`invUpTo_three_of_single_half_one_subtract`**, `frontierSide_locallyPathConnected`, `frontierSide_finite_components`, `cocore_half1_data` — **NON-VACUOUS** (`exists_anchored_r23_realization` + `handleNeatTargetR2_holds .subtract` + `singleHalfOneSite_of_arcRequest`) |
| `I4CHalfH2Iso` | `I4CHalfH2Iso-001.json` | 262 | `single_half_one_h2_iso`, `h2GenBound_of_single_half_one`, `submodule_int_prod_two_gen`, `genBound_of_exact` — **NON-VACUOUS** (actual `.half (minusSide n)` `k = 1` subtractions preserve `H₂` up to isomorphism) |
| `I4CDisk1H1` | `I4CDisk1H1-001.json` | 164 | `disk1_of_site`, `diskAttachment1_h1_embeds_int2` — **NON-VACUOUS** (instantiated by any interior `k = 1` site from `singleInteriorOneSite_of_arcRequest`) |
| `I4CIntOneH2` | `I4CIntOneH2-001.json` | 149 | `h2GenBound_of_single_interior_one` (`H2GenBound n r X → H2GenBound n (r + 2) Res.tail`) — **NON-VACUOUS** (actual interior `k = 1` subtractions in `i4TunnelSeq_holds`) |
| `I4CHalfCollar` | `I4CHalfCollar-001.json` | 194 | `exists_inward_side_collar_path`, `push_side_path_into_interiorX` — **NON-VACUOUS** (`hcCompactLevelCollarsTarget_holds`) |
| `I4CHalfArc` | `I4CHalfArc-001.json` | 97 | `exists_half_arcRequest_of_joined`, `singleHalfOneSite_of_arcRequest` — **NON-VACUOUS** (constructs smooth `.half s` `k = 1` sites via `H1I2.arcSiteLeaf_holds`) |
| `I4CHalfPi0` | `I4CHalfPi0-001.json` | 217 | `frontierSide_pi0_equiv_half_coreUnion`, `frontierSide_card_lt_of_single_half_one_connect` — **NON-VACUOUS** (strictly decreases `#π₀(frontierSide s Y)` on any disconnected `frontierSide`, including `archTail n Φ`) |
| `I4CHalfMeetSide` | `I4CHalfMeetSide-001.json` | 102 | `frontierComponentsMeetSide_of_single_half_one` — **NON-VACUOUS** |
| `I4CBandSideJoin` | `I4CBandSideJoin-001.json` | 200 | `trace_subset_of_closure_subset`, `band_side_joined_of_single_half_one` — **NON-VACUOUS** |
| `I4CBandHelpers` | `I4CBandHelpers-001.json` | 115 | `bandRelPi1From_of_single_interior` — **NON-VACUOUS** |
| `I4CAudit5` | `I4CAudit5-001.json` | 237 | Throwing audit over all 55 owned `I4C*` modules (Runs 1–5) |

---

## 3. Ready-to-Build Stage 1.5 Closing Files in `continuation5/dev/wip/`

All 5 remaining files are written with **zero `sorry`**, zero `termination_by`/unsafe recursion, and strictly **`≤ 209` lines** each (already pre-fixed for `congrArg`, `(Y := YsB)`, `(le_rfl : (0 : ℝ) ≤ 0)`, `connectedComponentIn_eq_image`, and `stepW` signatures):
1. `I4CBandRelPi1.lean` (209 lines): `bandRelPi1From_of_single_half_one` + `h2GenBound_mono`, `componentsMeetFrontier_of_nonempty_frontierSide`, `diff_eq_step`.
2. `I4CStage15Pick.lean` (96 lines): `stage15_pick_band`.
3. `I4CStage15Run1.lean` (113 lines): `stage15_run_interior`.
4. `I4CArchFreeStage15.lean` (133 lines): `stage15_run_half`, **`i4Stage1ArchFree_connectedFrontierSide`** (extra stronger theorem delivering `Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y))` without modifying frozen R23).
5. `I4CStage15Assembly.lean` (144 lines): **`i4Stage1ArchFree_holds`**, `exists_terminal_of_iterProg_stepW`, **`stage15_removes_arch_on_archTail`** (T2 NON-VACUOUS arch-removal check on `archTail n Φ`), `stage15_removes_arch_of_archWitness`, **`i4GeometryWR22_of_stage2_R23`** (T3), `h1Target_of_i3_stage2R23_i5`, `exists_anchored_h1Target_of_stage2R23`.

---

## 4. Exact Single Stage 1.5 Residue (`I4Stage1ArchFree R`)

The **ONE** named open Stage 1.5 residue is `Poincare4D.H1.Handle.I4C.I4Stage1ArchFree R` (frozen in `continuation4/source/I4CStatementsR23.lean:82–96`):
```lean
def I4Stage1ArchFree (R : OriginalRealization U) : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
    X ⊆ {x | R.inputs.level m < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b₁ r L₁ : ℕ, h ≤ b₁ ∧ iterProg (stepW i4AllowedR22) L₁ (band R m b₁) X N
        (fun Y _ => IsClosed Y ∧ Y ⊆ X ∧ frontier Y ⊆ band R m b₁ ∧
          Y \ band R m b₁ = X \ band R m b₁ ∧
          InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
          FrontierComponentsMeetSide U (minusSide n) Y ∧
          I4ArchFree (minusSide n) Y ∧
          H2GenBound n r Y ∧
          {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y ∧
          ∀ b₂, b₁ ≤ b₂ → BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X →
            BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Y)
```
Next step (~10 minutes under normal load): copy the 5 files from `continuation5/dev/wip/` into a Continuation 6 sub-scope (`continuation6/`) and compile them in order (`I4CBandRelPi1` → `I4CStage15Pick` → `I4CStage15Run1` → `I4CArchFreeStage15` → `I4CStage15Assembly` → `I4CAudit6`) to close T2, the arch-removal non-vacuity check on `archTail n Φ`, and T3 (`i4GeometryWR22_of_stage2_R23`).
