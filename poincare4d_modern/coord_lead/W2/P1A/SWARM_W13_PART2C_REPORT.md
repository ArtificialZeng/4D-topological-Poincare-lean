# AGY #48 v2 — `SwarmWhitney13_Part2C*` Final Consolidated M2 Seam Report

**Status:** **20/20 rooted `gate_file.sh` PASS across all 16/16 modular Lean 4 files (`< 900L` each, `10,170L` total)** — `0` errors, `0` file-local warnings, `0` `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/`implemented_by`/`opaque`/new `instance`, strictly `[propext, Classical.choice, Quot.sound]`, **zero edits and zero rebuilds** of frozen `Part1E..Part2B2` or any peer file (`git diff --name-only` is empty).

---

## 1. Executive Summary

We upgraded AGY #48's Milestone M2 engine (`Part1E`, `Part1F`, `Part2A`, `Part2B1`, `Part2B2a`, `Part2B2` — untouched) to peer `#66`'s consolidated final Frontier #2 seam ([SwarmV5BaseR3_02A_UnifiedSpec4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D.lean) & [SwarmV5BaseR3_02_UnifiedBaseAndM14D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D.lean)), discharging **all 38 fields** of `SwarmV5FinalM2 fb pre` — including **all 11 linear M2→M3 handoff fields** (`#65` / `#61 v2`):

1. `hW'_env_small_fine` — proved via `swarmV5Seal_m2_starUnion_small_fine` from `fb.W_small_doubleFine` & `pre.env_small_doubleFine`
2. `hW'_band_self_avoid` — preserved through Step 0, Stage 1 (`BandRadialScaled`), Stage 2 `CrossGeneric_v4`, and localized 1D segment dodging
3. `hW'_bodyDisc_eq` — frozen inside `Corner4 l` at Step 0 & Stage 1, and added to `K_prot l` in Stage 2 (plus `hW'_band_eq` outside `bandStart l`)
4. `cap_avoid_W'_dp` — `l₁ = l₂` from `hDf_nt2`; `l₁ ≠ l₂` from adding finite `Z_WU` (`(st.D l).core ∩ Ucore m b`) into `Z_avoid`
5. `W'_avoid_U_segs` — proved via elementary `N × N` grid-pigeonhole Lipschitz curve avoidance (`Part2C2a1`, zero measure-theory dependencies!) + localized `collarShearDisc` induction leaving self-DPs literally unchanged (`Part2C2a`)
6. `W'_avoid_U_M_par_hits` — proved by adding finite `Z_UM` (`Ucore m b ∩ Mcore j s`) into `Z_avoid`
7. `sym_model_disj_own_caps` — preserved in 1 line by fiberwise normal thinning (`Part2A.swarmW13_thin_symContractionSphere`) from `symFam.model_disj_own_caps`
8. `sym_transverse_U_caps` — small-`ε_sym` stability from `pre.U_transverse_M_par` + `pre.U_M_par_hit_interior`
9. `sym_transverse_sym` — small-`ε_sym` stability from `pre.M_par_transverse` + `pre.M_par_hit_interior`
10. `sym_pair_fill_U` — local `±MA_par / ±MB_par` parallel-sheet ribbon cancellation (`Part2C0b2`, `Part2C0c2`, `Part2C0c3`)
11. `sym_pair_fill_sym` — local `±MA_par / ±MB_par` parallel-sheet ribbon cancellation (`Part2C0b2`, `Part2C0c2`, `Part2C0c3`)

### Key Engineering Innovations
- **Eliminated ALL avoidable rib-box hypotheses (`Part2C1b1..b3`)**: Tightened the Part 1C ribbon push-off support constants (`108/100 → 104/100`, `106/100 → 103/100`, `104/100 → 102/100`, `-17/16 → -65/64`, `-33/32 → -129/128`), achieving `(37/32)² + (104/100)² + (65/64)² + (1/64)² ≈ 3.4503 < 3.515625 = (15/8)²` so `symRibBox{B,A}_tight` embeds simultaneously into `symRibBox{B,A}`, `Metric.ball 0 2 ∩ swarmW09CSymRibUnivBox`, and `swarmW09CSymCoreUnivBox`.
- **Cap-cutout-guarded Step 0 & Stage 1 (`Part2C1a`, `Part2C1c`, `Part2C1`)**: Perturbs each `W₀ l` independently (no `ℕ`-induction) to achieve transversality to `MA_par/MB_par` and avoid `M_bad`, freezing `Corner4 l` and directly using the `#20 v5`-guarded `pre.x_sym_unique_model` (`1/128 < symRadSqB q.1 → 1/128 < symRadSqA q.1`) for all `0 < ε ≤ 1/64` (eliminating `symPoleOpenNbhd` and `exists_eps_avoid_symCore_on_compact`!).
- **Self-DP-preserving 1D segment avoidance (`Part2C2a1`, `Part2C2a`)**: Elementary `N × N` grid pigeonhole (`swarmW13_part2C_exists_ball_avoid_lipschitz_Icc`) shows finitely many Lipschitz curves `[0, 1] → Euc 2` cannot cover `Metric.ball 0 η`; combined with `hD_nt2` (no segment hit sits on a self-DP of `D`), each localized `radialBump2D` `collarShearDisc` leaves the self-double-point locus literally unchanged.
- **2-line `K_prot` QNF clearance (`Part2C2b`)**: Adding `Set.range (W₀ m).core ∩ Corner4 m` to `ClAll k` (`m ≠ k`) gives `hKprot_no_self` (via `fb.hQNF_own_inj`), `hKprot_av_E` (via `fb.U_avoid_whitney_in_chart` + `st.clAll_av`), and `hKprot_av_Z` uniformly in a few lines across `BP k ∪ BodyD k ∪ {x_sym k}`.

---

## 2. Two Genuine Seam Findings in Frozen `SwarmV5BaseR3_02A_UnifiedSpec4D.lean` (R4 & R5)

We audited `SwarmV5FinalM1Pre` and `SwarmV5FinalM2` directly and isolated exactly **two genuine minimal seam conditions** (zero avoidable assumptions):

### R4 — `northPoleS2` Sign-Flip Obstruction (**Formally Proved** as Flagship C)
- **Location:** [SwarmV5BaseR3_02A_UnifiedSpec4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D.lean#L759-L776) (`sym_pair_fill_U` L759, `sym_pair_fill_sym` L774).
- **Root cause:** `swarmV5SphereCoreAt` defines `sphereReflectTo q` to be `id` (`det = +1`) at `q = northPoleS2` and a Householder reflection (`det = -1`) at every `q ≠ northPoleS2`. Thus a single transverse intersection at `northPoleS2` flips the sign of exactly one hit relative to the globally oriented atlas `sphereLocalCoreMap4D`, leaving `#{sgn = true} - #{sgn = false} = ±2 ≠ 0`.
- **Formal obstruction:** `swarmW13_part2C_northPole_sign_obstruction` (`Part2C0c1`, gated `visited=52,553`) proves **NO** `swarmV5SphereCoreAt`-sign-reversing involution exists whenever `(symFam.sph k).sphere.core northPoleS2` hits `swarmV5FinalUCore fb l b` at a unique preimage `x₀`.
- **2-line fix in `02A:759,774`:** Replace `swarmV5SphereCoreAt` (evaluated at `0`) with globally orientation-consistent `sphereLocalCoreMap4D` (evaluated at `sphereLocalCoord4D`), matching `SwarmV5FinalM2Consistent` (Flagship A) and `#61 v2`'s `SwarmV5Seal_03B1`. Alternatively, keeping `02A` verbatim requires the 1-point predicate:
```lean
def SwarmW13Part2CNorthPoleClear (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) : Prop :=
  let zeroD : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  (∀ k l (b : Bool) (x : ClosedD2), (pre.MB_par k).core zeroD ≠ swarmV5FinalUCore fb l b x) ∧
  (∀ k l (s : Bool) (u : ClosedD2), (k, true, zeroD) ≠ (l, s, u) →
    (pre.MB_par k).core zeroD ≠ (if s then (pre.MB_par l).core else (pre.MA_par l).core) u)
```

### R5 — Strict `0 < ε` vs `0 ≤ ε` Gap in `M_int_avoid_neck_rib`
- **Location:** [SwarmV5BaseR3_02A_UnifiedSpec4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D.lean#L515-L518) (`M_int_avoid_neck_rib`).
- **Root cause:** `M_int_avoid_neck_rib` requires `0 < ε` instead of `0 ≤ ε`. On `49/64 ≤ q₂² ≤ 63/64`, `symB2(q₂) = 1`, so `symCore ε q = (-1, ±ε, q₀, q₁) → (-1, 0, q₀, q₁) ∈ symNeckSet 0` as `ε → 0⁺`. An abstract `pre` with `M_B(u, v) = (-1 + v₀, 2 v₁, 1/8 + u₀, u₁)` satisfies `M_int_avoid_neck_rib` for all `0 < ε` (`z₁ = 0 ≠ ±ε`), yet hits `symNeckSet 0` at `u = 0` and hits `symNeckSet ε` inside `M_B`'s normal tube `‖v‖ ≤ 2ε / η_M`.
- **1-character fix in `02A:515`:** Relax `0 < ε` to `0 ≤ ε`. Note that `#66`'s concrete witness in [SwarmV5BaseR3_02_UnifiedBaseAndM14D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D.lean#L595-L620) **already satisfies `SwarmW13Part2CNeck0Clear` unconditionally** (since `symNeckSet 0 ⊆ swarmW09CSymCoreUnivBox` by closure as `ε → 0⁺`).
```lean
def SwarmW13Part2CNeck0Clear (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) : Prop :=
  ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
      (pre.C_par k).scaledEmbed '' symNeckSet 0
```

---

## 3. Flagship Theorems & Exact Remaining Hypotheses

| Flagship | Theorem (`Poincare4DModern.Core.*`) | Module | Extra Hypotheses | Target Conclusion | `visited` |
| :--- | :--- | :--- | :--- | :--- | ---: |
| **Flagship A** | `swarmW13_part2C_finalM2_consistent_of_neck0` | `Part2C2` | `SwarmW13Part2CNeck0Clear fb pre` | `Nonempty (SwarmV5FinalM2Consistent fb pre)` | `54,692` |
| **Flagship B** | `swarmW13_part2C_finalM2_of_neck0_and_northPoleClear` | `Part2C2` | `SwarmW13Part2CNeck0Clear fb pre`, `SwarmW13Part2CNorthPoleClear fb pre` | `Nonempty (SwarmV5FinalM2 fb pre)` (**literal**) | `54,691` |
| **Corollary** | `swarmW13_part2C_p1a_of_M3_and_neck0_northPoleClear` | `Part2C2` | `∃ fb pre, Neck0Clear ∧ NorthPoleClear`, `SwarmV5FinalM3Hyp` | `P1AWhitneyCompletionHyp_v5_canon` (**literal**) | `55,182` |
| **Flagship C** | `swarmW13_part2C_northPole_sign_obstruction` | `Part2C0c1` | None (pure obstruction theorem) | `¬∃ inv, Involutive inv ∧ sign-reversing` for `swarmV5SphereCoreAt` | `52,553` |

---

## 4. Complete Module Inventory (`16/16` Files, All `< 900L`, Zero Warnings)

| # | File (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_*`) | Lines | SHA-256 | Role |
| :-: | :--- | ---: | :--- | :--- |
| 1 | [Part2C0a_ConstOffsetStability4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0a_ConstOffsetStability4D.lean) | 701 | `ec98870e1d577f1da8da65e254968c7539ab1d115536b0ebec4e3f173a18352e` | Constant normal-offset transverse stability (`ne` & `self`) |
| 2 | [Part2C0b1_CapDecompAndSigns4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0b1_CapDecompAndSigns4D.lean) | 896 | `7e717599b10cbeaacc45789aedafc0ed6fdc36f05d53ae061f47766f5c1ecbe8` | `1/64` cap decomposition, `sign_swap`, local/reflect signs |
| 3 | [Part2C0b2_DirectRibbonFill4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0b2_DirectRibbonFill4D.lean) | 587 | `64a11d4b0fd09e74c88de6a38a910f47844bc1a32fbe8de8ed2748c0e3fa3b40` | Direct `±`-sheet ribbon cancellation discs (`A` & `B`) |
| 4 | [Part2C0c1_SymStabilityHelpers4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0c1_SymStabilityHelpers4D.lean) | 798 | `6ab4b8bc55f7ff99297ba70097e0ca88104592b28eace3b0ce5dea88573f0578` | `SwarmW13Part2CSymStabilityOutput`, `.ofCoreEq`, **Flagship C** |
| 5 | [Part2C0c2_SymPairBuilders4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0c2_SymPairBuilders4D.lean) | 746 | `e26b81ddf87ad97c65735a43f0adabb58b754c4d634c3ca77780a4abbbf9a189` | `buildU_pair`, `buildS_pair`, `fold_min` |
| 6 | [Part2C0c3_FamilyEpsStability4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0c3_FamilyEpsStability4D.lean) | 380 | `dfc57ecdd6103ba989c0d39e58f71c597b532921141b42c5cf72f1839b378ec0` | Uniform family `ε_stab` threshold engine |
| 7 | [Part2C1a_Step0TransverseToMPar4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1a_Step0TransverseToMPar4D.lean) | 560 | `8ad62aa2269af313b13d514db89640f2df975d6a0cc73f285331f79c5e6f2cd8` | Unconditional Step 0 (`W_s0 ⋔ M_par`, corner freezing) |
| 8 | [Part2C1b1_TightRibPushoff4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1b1_TightRibPushoff4D.lean) | 524 | `352b34bf11e126c8c5cd11266f33514cea4a7238a3cca489571c6327a9055c97` | Tight `‖z‖ ≤ 15/8` ribbon push-off boxes & diffeos (`A` & `B`) |
| 9 | [Part2C1b2_TightFinishB4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1b2_TightFinishB4D.lean) | 642 | `3871ca20d6e8a246c6bdee4d6413ef14a9f4caa5842d069f7d5c001cb936f7a9` | Tight B-side single-hit ribbon finish |
| 10 | [Part2C1b3_TightFinishA4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1b3_TightFinishA4D.lean) | 444 | `cd74b4f45aa4cad8677860e79797bc83eeb1988b331f61dacf6a194fce6b463c` | Tight A-side single-hit ribbon finish |
| 11 | [Part2C1c_GuardedStage1Setup4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1c_GuardedStage1Setup4D.lean) | 540 | `cab7dfcfaa86ce7590ed30a20964cbed956c709ddce28c3651ac4024afca4457` | `SwarmW13Part2CNeck0Clear`, per-hit Stage 0–1 guide tubes |
| 12 | [Part2C1_GuardedStage1AndEpsStability4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1_GuardedStage1AndEpsStability4D.lean) | 879 | `179ce87b410c4bd69752f63e470417dba2936a1d6aaf1260b6ba6d01d1b7c963` | Guarded Stage-1 multi-sphere ribbon push-off + `hSymStab` |
| 13 | [Part2C2a1_LipschitzCurveAvoid4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2a1_LipschitzCurveAvoid4D.lean) | 587 | `a5f5a00399e92cc2bb1d21ef1443838872ca3433f8ce86af0e7bcc2461de92f5` | `N × N` grid pigeonhole + local curve shift + `USegSet` finiteness |
| 14 | [Part2C2a_CurveAvoidanceStep4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2a_CurveAvoidanceStep4D.lean) | 555 | `fd57eec8979933d970b7dd147ff7cf309b4a79ef33e5e2b8ce514562b424aa0c` | Self-DP-preserving localized finite 1D segment avoidance step |
| 15 | [Part2C2b_Stage2Sweep4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2b_Stage2Sweep4D.lean) | 886 | `2f3acddb9885567f3bd75fd5f5dd2a12d3be9dd98e81e9243855155df698b201` | Countable `CrossGeneric_v4` + `Z_WU`/`Z_UM` + `USegSet` sweep |
| 16 | [Part2C2_FinalM2SeamClosure4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2_FinalM2SeamClosure4D.lean) | 445 | `9cdb2fd03a1973b47f6d1bdfd2d8bdba7cd951bd505a46fdf189ff9ee312d99d` | Fiberwise thinning, `SwarmV5FinalM2Consistent`, **Flagships A, B, Cor** |
| | **Total** | **10,170** | | **Max line count = `896L < 900L`** |

---

## 5. Hygiene & Git Isolation Verification

- **`git diff --name-only`**: empty (zero tracked/frozen/peer files modified; `Part1E..Part2B2` untouched).
- **Comment-stripped regex scan** (`\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|opaque)\b|^\s*instance\b` after stripping `--` and nested `/- ... -/` comments across all 16 `Part2C*.lean` files): **`TOTAL_HYGIENE_HITS=0`**.
- **Compiler diagnostics**: `0` errors and `0` file-local warnings on every `Part2C*` target (`lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C2_FinalM2SeamClosure4D` succeeded cleanly, `3923` jobs).

---

## 6. Verbatim Rooted `gate_file.sh` Verification Logs (`20/20` PASS)

### Top Flagships & R4 Obstruction (Full Output with Printed Types)

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2_FinalM2SeamClosure4D.lean 02:51:17Z sha256=9cdb2fd03a1973b47f6d1bdfd2d8bdba7cd951bd505a46fdf189ff9ee312d99d
WALK root=Poincare4DModern.Core.swarmW13_part2C_finalM2_consistent_of_neck0 visited=54692
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmW13_part2C_finalM2_consistent_of_neck0 : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η_fill : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι}
  {A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))}
  (fb : Poincare4DModern.Core.SwarmV5FinalBase η_fill P A) (pre : Poincare4DModern.Core.SwarmV5FinalM1Pre fb),
  Poincare4DModern.Core.SwarmW13Part2CNeck0Clear fb pre →
    Nonempty (Poincare4DModern.Core.SwarmV5FinalM2Consistent fb pre)
exit=0 02:51:31Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2_FinalM2SeamClosure4D.lean 02:51:17Z sha256=9cdb2fd03a1973b47f6d1bdfd2d8bdba7cd951bd505a46fdf189ff9ee312d99d
WALK root=Poincare4DModern.Core.swarmW13_part2C_finalM2_of_neck0_and_northPoleClear visited=54691
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmW13_part2C_finalM2_of_neck0_and_northPoleClear : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η_fill : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι}
  {A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))}
  (fb : Poincare4DModern.Core.SwarmV5FinalBase η_fill P A) (pre : Poincare4DModern.Core.SwarmV5FinalM1Pre fb),
  Poincare4DModern.Core.SwarmW13Part2CNeck0Clear fb pre →
    Poincare4DModern.Core.SwarmW13Part2CNorthPoleClear fb pre → Nonempty (Poincare4DModern.Core.SwarmV5FinalM2 fb pre)
exit=0 02:51:31Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2_FinalM2SeamClosure4D.lean 02:51:17Z sha256=9cdb2fd03a1973b47f6d1bdfd2d8bdba7cd951bd505a46fdf189ff9ee312d99d
WALK root=Poincare4DModern.Core.swarmW13_part2C_p1a_of_M3_and_neck0_northPoleClear visited=55182
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmW13_part2C_p1a_of_M3_and_neck0_northPoleClear : (∀
    (η_fill : Poincare4DModern.Core.ControlRadius) {M : Type} [inst : MetricSpace M]
    [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
    [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
    {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type}
    (P :
      Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι)
    (A :
      Poincare4DModern.Core.Stage3CassonGeometricData P
        (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))),
    ∃ fb pre,
      Poincare4DModern.Core.SwarmW13Part2CNeck0Clear fb pre ∧
        Poincare4DModern.Core.SwarmW13Part2CNorthPoleClear fb pre) →
  Poincare4DModern.Core.SwarmV5FinalM3Hyp → Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon
exit=0 02:51:32Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0c1_SymStabilityHelpers4D.lean 02:51:17Z sha256=6ab4b8bc55f7ff99297ba70097e0ca88104592b28eace3b0ce5dea88573f0578
WALK root=Poincare4DModern.Core.swarmW13_part2C_northPole_sign_obstruction visited=52553
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmW13_part2C_northPole_sign_obstruction : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η_fill : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι}
  {A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))}
  (fb : Poincare4DModern.Core.SwarmV5FinalBase η_fill P A) (pre : Poincare4DModern.Core.SwarmV5FinalM1Pre fb)
  {ε : fb.B.S3.S.κ → ℝ},
  (∀ (k : fb.B.S3.S.κ), 0 < ε k) →
    (∀ (k : fb.B.S3.S.κ), ε k ≤ pre.ηM_sym k / 2) →
      ∀
        (symFam :
          Poincare4DModern.Core.SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε),
        Poincare4DModern.Core.SwarmW13Part2CSymStabilityOutput fb pre ε symFam.sph →
          ∀ (k l : fb.B.S3.S.κ) (b : Bool) (x₀ : ↑Poincare4DModern.Core.ClosedD2),
            (symFam.sph k).sphere.core Poincare4DModern.Core.northPoleS2 =
                (Poincare4DModern.Core.swarmV5FinalUCore fb l b) x₀ →
              (∀ (x : ↑Poincare4DModern.Core.ClosedD2),
                  (symFam.sph k).sphere.core Poincare4DModern.Core.northPoleS2 =
                      (Poincare4DModern.Core.swarmV5FinalUCore fb l b) x →
                    x = x₀) →
                have f := (symFam.sph k).sphere.core;
                have g := Poincare4DModern.Core.swarmV5FinalUCore fb l b;
                have gMap :=
                  if b = true then Poincare4DModern.Core.discCoreMap4D (fb.U.meridianB_tubed l)
                  else Poincare4DModern.Core.discCoreMap4D (fb.U.meridianA_tubed l);
                ¬∃ inv,
                    Function.Involutive inv ∧
                      ∀ (p : ↑{p | f p.1 = g p.2}),
                        decide
                            (0 <
                              Poincare4DModern.Core.manifoldTransverseSign4D P.orient
                                (Poincare4DModern.Core.swarmV5SphereCoreAt (symFam.sph k).sphere (↑(inv p)).1) gMap 0
                                ↑(↑(inv p)).2) =
                          !decide
                              (0 <
                                Poincare4DModern.Core.manifoldTransverseSign4D P.orient
                                  (Poincare4DModern.Core.swarmV5SphereCoreAt (symFam.sph k).sphere (↑p).1) gMap 0
                                  ↑(↑p).2)
exit=0 02:51:31Z
```

### All 16 Remaining Module-Level Gated Roots (`WALK` Summary Lines)

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0a_ConstOffsetStability4D.lean 02:53:47Z sha256=ec98870e1d577f1da8da65e254968c7539ab1d115536b0ebec4e3f173a18352e
WALK root=Poincare4DModern.Core.swarmW13_part2C_twoDisc_constOffset_stability_ne visited=38223
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:54:01Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0b1_CapDecompAndSigns4D.lean 02:53:47Z sha256=7e717599b10cbeaacc45789aedafc0ed6fdc36f05d53ae061f47766f5c1ecbe8
WALK root=Poincare4DModern.Core.swarmW13_part2C_symCapB_local_sign_eq visited=37084
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:54:14Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0b2_DirectRibbonFill4D.lean 02:53:47Z sha256=64a11d4b0fd09e74c88de6a38a910f47844bc1a32fbe8de8ed2748c0e3fa3b40
WALK root=Poincare4DModern.Core.swarmW13_part2C_sym_ribbonB_fill visited=33566
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:54:01Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0c2_SymPairBuilders4D.lean 02:53:47Z sha256=e26b81ddf87ad97c65735a43f0adabb58b754c4d634c3ca77780a4abbbf9a189
WALK root=Poincare4DModern.Core.swarmW13_part2C_buildU_pair visited=52831
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:54:16Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C0c3_FamilyEpsStability4D.lean 02:52:02Z sha256=dfc57ecdd6103ba989c0d39e58f71c597b532921141b42c5cf72f1839b378ec0
WALK root=Poincare4DModern.Core.swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill visited=53141
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:52:25Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1a_Step0TransverseToMPar4D.lean 02:52:02Z sha256=8ad62aa2269af313b13d514db89640f2df975d6a0cc73f285331f79c5e6f2cd8
WALK root=Poincare4DModern.Core.swarmW13_part2C_exists_step0 visited=53512
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:52:23Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1b1_TightRibPushoff4D.lean 02:52:02Z sha256=352b34bf11e126c8c5cd11266f33514cea4a7238a3cca489571c6327a9055c97
WALK root=Poincare4DModern.Core.swarmW13_part2C_exists_ribPushoffB_tight visited=35784
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:52:41Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1b1_TightRibPushoff4D.lean 02:54:01Z sha256=352b34bf11e126c8c5cd11266f33514cea4a7238a3cca489571c6327a9055c97
WALK root=Poincare4DModern.Core.swarmW13_part2C_exists_ribPushoffA_tight visited=35792
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:54:32Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1b2_TightFinishB4D.lean 02:52:02Z sha256=3871ca20d6e8a246c6bdee4d6413ef14a9f4caa5842d069f7d5c001cb936f7a9
WALK root=Poincare4DModern.Core.swarmW13_part2C_singleHit_finishB_tight visited=36766
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:53:12Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1b3_TightFinishA4D.lean 02:52:02Z sha256=cd74b4f45aa4cad8677860e79797bc83eeb1988b331f61dacf6a194fce6b463c
WALK root=Poincare4DModern.Core.swarmW13_part2C_singleHit_finishA_tight visited=36775
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:53:12Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1c_GuardedStage1Setup4D.lean 02:52:23Z sha256=cab7dfcfaa86ce7590ed30a20964cbed956c709ddce28c3651ac4024afca4457
WALK root=Poincare4DModern.Core.swarmW13_part2C_build_stage1_setup visited=52437
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:52:39Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C1_GuardedStage1AndEpsStability4D.lean 02:52:25Z sha256=179ce87b410c4bd69752f63e470417dba2936a1d6aaf1260b6ba6d01d1b7c963
WALK root=Poincare4DModern.Core.swarmW13_part2C_exists_stage1_with_epsStability visited=54445
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:52:51Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2a1_LipschitzCurveAvoid4D.lean 02:54:01Z sha256=a5f5a00399e92cc2bb1d21ef1443838872ca3433f8ce86af0e7bcc2461de92f5
WALK root=Poincare4DModern.Core.swarmW13_part2C_exists_ball_avoid_lipschitz_Icc visited=18664
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:54:18Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2a1_LipschitzCurveAvoid4D.lean 02:52:40Z sha256=a5f5a00399e92cc2bb1d21ef1443838872ca3433f8ce86af0e7bcc2461de92f5
WALK root=Poincare4DModern.Core.swarmW13_part2C_finite_USegList visited=52142
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:52:57Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2a_CurveAvoidanceStep4D.lean 02:52:41Z sha256=fd57eec8979933d970b7dd147ff7cf309b4a79ef33e5e2b8ce514562b424aa0c
WALK root=Poincare4DModern.Core.swarmW13_part2C_cutoff_avoid_finite_1D_segs visited=38858
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:52:57Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney13_Part2C2b_Stage2Sweep4D.lean 02:52:51Z sha256=2f3acddb9885567f3bd75fd5f5dd2a12d3be9dd98e81e9243855155df698b201
WALK root=Poincare4DModern.Core.swarmW13_part2C_stage2_sweep visited=53748
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:53:26Z
```
