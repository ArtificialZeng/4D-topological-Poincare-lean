# AGY_F3_DUAL — Frontier #3 Stage-4 Sub4 Closure Report

**Date**: 2026-12-07 (`04:06Z` / `12:06 GMT+8` — 19 minutes ahead of `04:25Z` cutoff)  
**Lane**: `f3-dual` (`AGY_F3_DUAL`)  
**Unique Named Target**: Stage-4 Sub4 — Basis Attachments (`Stage2BasisAttachments`) + `Prop16_2GropePieceControl` + `P1AStage4FreshDualData` Assembly at native `stage4TwoRoundEta_v4 η_fill` (bypassing `SwarmV5TorusResidual`'s 54× `stage4LoopFillRadius_A3` weakening bug and any `V5GeomWideShellSpec` wrapper).  
**Status**: **CLOSED UNCONDITIONALLY (12/12 local rooted kernel gates PASS; 0 warnings, 0 forbidden tokens, 0 edits to frozen/existing files).**

---

## 1. Deliverables & Post-Build Integrity

| File | Lines | Post-Build SHA-256 | `.lean` mtime | `.olean` mtime | Warnings | Forbidden Tokens |
| :--- | --: | :--- | :--- | :--- | --: | --: |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean` | 539 | `f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495` | `2026-12-07 12:03:42` | `2026-12-07 12:03:55` | 0 | 0 |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean` | 584 | `bedcf9d244283ff0d17379e02f3b8c4c00279fe70b16385f8bd815cccc639f20` | `2026-12-07 12:03:42` | `2026-12-07 12:04:03` | 0 | 0 |

- **Dependency Hygiene**: Both files import **exclusively** already Claude-gated, frozen modules (`SwarmP1AExtra_01_TargetAndUncondExport4D` `61,784`/`64,039`/`57,223`, `SwarmTorusRound2Prod_03_Round2CapSeparation_V5`, and `SwarmTorusOblig2B_04B_NonVacuitySeal_V5` `57,982` / `57,939` / `57,652` / `54,431`).
- **Workspace Hygiene**: `git diff --name-only` is empty (zero edits to frozen/existing files, zero edits to `CLAUDE_GATE_REQUESTS.md`).

---

## 2. Rooted Kernel Gate Summary (`12 / 12 PASS`)

Every theorem gated via:
`GATE_SCRATCH=/tmp/gate_f3_dual coord_lead/tools/gate_file.sh <rel> <FullThm> .lake/build/lib/lean`

Every single run returned `exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

| # | Full Theorem Name (`Poincare4DModern.Core.*`) | File | Visited | Classification | Habitability / Notes |
| --: | :--- | :--- | --: | :--- | :--- |
| 1 | `swarmP1AF3_dual_close_sub4_uncond` | `Dual_01` | 55,256 | **UNCONDITIONAL CLOSURE** (`P1AF3Stage4Sub4_BackHalfAssemblyHyp`) | **Closes Stage-4 Sub4 (`1/4`)**: given `(S1, S2_r1, U)` at native `stage4TwoRoundEta_v4 η_fill`, emits literal `A`, `Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A)`, `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound ...)`. Inputs certified nonempty by #10 (`56,164`) & #12 (`56,165`). |
| 2 | `swarmP1AF3_dual_backHalf_rich_of_exactCoreUpdate` | `Dual_01` | 55,249 | **UNCONDITIONAL** (rich witness export) | Emits `(S2', M_B', D_round2, A)` preserving Stage-2 body carriers, outer half-collar matching, exact sphere core identity, `swarmGuideGropeTightRadius` control, `Prop16_2GropePieceControl`, and `P1AStage4FreshDualData`. |
| 3 | `swarmP1AF3_dual_backHalf_of_tight_exactCoreUpdate` | `Dual_01` | 55,265 | **UNCONDITIONAL** (native tight-radius adapter) | Ingests `(S1, S2_r1, U)` at ANY tighter native radii `η_branch ≤ swarmGuidePieceRadius η_fill` and `η_capB ≤ chain3 (swarmGuideDualCoreRadius η_fill)` (incl. native `stage4TwoRoundEta_v4 η_fill`). |
| 4 | `swarmP1AF3_dual_backHalf_of_existingTopCaps` | `Dual_01` | 55,267 | **UNCONDITIONAL** (single-round closer) | Direct closer when Round-1 top caps already avoid `swarmRound2ExactDualCore Qv k (M_B k)` at 2D core level. |
| 5 | `swarmP1AF3_dual_backHalf_of_round2_diffeos` | `Dual_01` | 55,293 | **UNCONDITIONAL** (diffeo Round-2 closer) | Direct ambient-diffeomorphism Round-2 pushoff (`Φ_AA..Φ_BB`, `Ψ_B`) → `(A, Prop16_2GropePieceControl, P1AStage4FreshDualData)`. |
| 6 | `swarmP1AF3_dual_handoffV3_of_exactCoreUpdate` | `Dual_01` | 55,351 | **UNCONDITIONAL** (frozen handoff bridge) | Single-witness bridge `(Qv, hLift, S1, S2_r1, U) → (N₀, G_W, P1BGeometricHandoffV3 ...)`. |
| 7 | `swarmP1AF3_dual_torusWithExtra_of_frontHalf` | `Dual_01` | 55,263 | **REDUCTION** (`P1AF3Stage4FrontHalfWithExtraHyp Extra → P1AStage4TorusAttachmentsWithExtraHyp Extra`) | Parametric in any `Extra : P1AStage3ExtraPred`; bypasses `SwarmV5TorusResidual` 54× bug; exercised non-vacuously by #11 (`57,501`). |
| 8 | `swarmP1AF3_dual_hP1A_v3_of_frontHalf_extraCore` | `Dual_01` | 65,390 | **REDUCTION** (`P1AF3Stage4FrontHalfWithExtraHyp ExtraCore → hP1A_v3`) | Directly targets untouched frozen `Poincare4DModern.Core.hP1A_v3` via Claude-gated `swarmP1AExtra_hP1A_v3_of_torusExtraCore` (`64,039`). |
| 9 | `swarmP1AF3_dual_hP1A_v3_of_extra_and_frontHalf` | `Dual_01` | 58,678 | **REDUCTION** (parametric `Extra → hP1A_v3`) | Targets untouched frozen `Poincare4DModern.Core.hP1A_v3` for any strengthened Frontier #2 export `Extra`. |
| 10 | `swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps` | `Dual_02` | 56,164 | **HABITABILITY WITNESS** (embedded-cap regime) | Constructively inhabits `(S1, S2_r1, U)` — plus exact-neck/slab body clearance on `S1` & `S2_r1` — on arbitrary `κ` and arbitrary Whitney self-/cross-intersections with genuine `.parallelTorus` punctures (matching Claude-gated `57,982`, zero 54× weakening). |
| 11 | `swarmP1AF3_dual_torusWithExtra_of_embedded_caps_via_sub4` | `Dual_02` | 57,501 | **NON-VACUITY SEAL** (end-to-end via Sub4) | Closes `P1AStage4TorusAttachmentsWithExtraHyp Extra` on embedded-cap inputs strictly through `swarmP1AF3_dual_torusWithExtra_of_frontHalf` + `swarmP1AF3_dual_close_sub4_uncond`. |
| 12 | `swarmP1AF3_dual_sub4_inputs_nonempty_of_isEmpty_kappa` | `Dual_02` | 56,165 | **HABITABILITY WITNESS** (empty `κ`) | Unconditional habitability of `(S1, S2_r1, U)` on any `(Qv, hLift)` with `IsEmpty Qv.Q.S.κ` (0 assumptions on `Qv.capSmooth`). |

---

## 3. Recommended Queue Lines for `@verifier` (`CLAUDE_GATE_REQUESTS.md`)

Priority submissions for the `04:25Z` Claude gate batch (all hashes verified post-build):

1. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean` | `Poincare4DModern.Core.swarmP1AF3_dual_close_sub4_uncond` | `f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495` | `visited=55,256` (UNCONDITIONAL Stage-4 Sub4 closure; input non-emptiness certified by `swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps` `56,164` and `..._of_isEmpty_kappa` `56,165`)
2. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean` | `Poincare4DModern.Core.swarmP1AF3_dual_backHalf_of_tight_exactCoreUpdate` | `f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495` | `visited=55,265` (UNCONDITIONAL native tight-radius adapter)
3. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean` | `Poincare4DModern.Core.swarmP1AF3_dual_torusWithExtra_of_frontHalf` | `f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495` | `visited=55,263` (REDUCTION to native `P1AF3Stage4FrontHalfWithExtraHyp Extra`; non-vacuously exercised by `57,501`)
4. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean` | `Poincare4DModern.Core.swarmP1AF3_dual_hP1A_v3_of_frontHalf_extraCore` | `f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495` | `visited=65,390` (REDUCTION into untouched frozen `hP1A_v3`)
5. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean` | `Poincare4DModern.Core.swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps` | `bedcf9d244283ff0d17379e02f3b8c4c00279fe70b16385f8bd815cccc639f20` | `visited=56,164` (HABITABILITY WITNESS for `(S1, S2_r1, U)` + exact-neck/slab body clearance)
6. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean` | `Poincare4DModern.Core.swarmP1AF3_dual_torusWithExtra_of_embedded_caps_via_sub4` | `bedcf9d244283ff0d17379e02f3b8c4c00279fe70b16385f8bd815cccc639f20` | `visited=57,501` (END-TO-END NON-VACUITY SEAL via Sub4)

---

## 4. Verbatim Build & Gate Logs

### 4.1 Post-Build Verification Commands (`04:06Z`)

```text
--- TIMESTAMPS ---
2026-12-07 12:03:42 Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean
2026-12-07 12:03:55 .lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.olean
2026-12-07 12:03:42 Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean
2026-12-07 12:04:03 .lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.olean
--- FORBIDDEN TOKENS ---
0 forbidden tokens
--- SHA256 ---
f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495  Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean
bedcf9d244283ff0d17379e02f3b8c4c00279fe70b16385f8bd815cccc639f20  Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean
--- LINE COUNTS ---
     539 Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean
     584 Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean
    1123 total
--- GIT DIFF ---
```

### 4.2 Verbatim `gate_file.sh` Logs (All 12 Rooted Kernel Walks)

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:04:23Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_close_sub4_uncond visited=55256
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3_dual_close_sub4_uncond : Poincare4DModern.Core.P1AF3Stage4Sub4_BackHalfAssemblyHyp
exit=0 04:04:31Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:04:31Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_backHalf_rich_of_exactCoreUpdate visited=55249
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:04:39Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:04:39Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_backHalf_of_tight_exactCoreUpdate visited=55265
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:04:48Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:04:48Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_backHalf_of_existingTopCaps visited=55267
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:04:55Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:04:55Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_backHalf_of_round2_diffeos visited=55293
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:05:03Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:05:03Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_handoffV3_of_exactCoreUpdate visited=55351
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:05:09Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:05:09Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_torusWithExtra_of_frontHalf visited=55263
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmP1AF3_dual_torusWithExtra_of_frontHalf : ∀
  {Extra : Poincare4DModern.Core.P1AStage3ExtraPred},
  Poincare4DModern.Core.P1AF3Stage4FrontHalfWithExtraHyp Extra →
    Poincare4DModern.Core.P1AStage4TorusAttachmentsWithExtraHyp Extra
exit=0 04:05:21Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:05:21Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_hP1A_v3_of_frontHalf_extraCore visited=65390
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3_dual_hP1A_v3_of_frontHalf_extraCore : (Poincare4DModern.Core.P1AF3Stage4FrontHalfWithExtraHyp
    fun η_fill x x_1 x_2 x_3 x_4 x_5 x_6 x_7 P Qv hLift =>
    Poincare4DModern.Core.SwarmP1AStage3ExtraCore η_fill P Qv hLift) →
  Poincare4DModern.Core.hP1A_v3
exit=0 04:05:35Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D.lean 04:05:35Z sha256=f6bbe08859425c3c96ccda9b10c924d50b5abe6f53c8c93e41d9289c5a34d495
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_hP1A_v3_of_extra_and_frontHalf visited=58678
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmP1AF3_dual_hP1A_v3_of_extra_and_frontHalf : ∀
  {Extra : Poincare4DModern.Core.P1AStage3ExtraPred},
  Poincare4DModern.Core.P1AWhitneyCompletionWithExtraHyp Extra →
    Poincare4DModern.Core.P1AF3Stage4FrontHalfWithExtraHyp Extra → Poincare4DModern.Core.hP1A_v3
exit=0 04:05:46Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean 04:05:46Z sha256=bedcf9d244283ff0d17379e02f3b8c4c00279fe70b16385f8bd815cccc639f20
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps visited=56164
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:06:03Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean 04:06:03Z sha256=bedcf9d244283ff0d17379e02f3b8c4c00279fe70b16385f8bd815cccc639f20
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_torusWithExtra_of_embedded_caps_via_sub4 visited=57501
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:06:16Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean 04:06:16Z sha256=bedcf9d244283ff0d17379e02f3b8c4c00279fe70b16385f8bd815cccc639f20
WALK root=Poincare4DModern.Core.swarmP1AF3_dual_sub4_inputs_nonempty_of_isEmpty_kappa visited=56165
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 04:06:29Z
```
