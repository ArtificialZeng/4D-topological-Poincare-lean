# AGY #68 — Frontier #2 Final M3 Closer & Unconditional P1A Bridge Report (`SwarmV5FinalM3`)

**Status: COMPLETE — ALL 15 MODULES COMPILED (0 ERRORS, 0 WARNINGS) & 14 ROOT-GATE CHECKS PASSED (`exit=0`).**

- **Headline Result — Unconditional Frontier #2 Closure**:
  - `Poincare4DModern.Core.swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon : Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`
  - **0 hypotheses**, `visited=61781`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, axioms `[propext, Quot.sound, Classical.choice]`, `exit=0`.
- **Headline M3 Theorems**:
  - **Phase 1 Floor (Msg 06 §3)**: `swarmV5FinalM3_of_sublemmas` (`visited=52217`) & `swarmV5FinalM3_m4_of_M2_and_sublemmas` (`visited=60247`).
  - **Seam-Gap Witnesses (approved as Amendment A1 in `CLAUDE_LEAD_MSG_07.md` §1)**: `swarmV5FinalM3_etaFill_zero_headroom_symScale` (`visited=19466`) & `swarmV5FinalM3_fineFill_starUnion_ok` (`visited=13684`).
  - **Unconditional 28/30 Theorem on Frozen `(fb, pre, m2)`**: `swarmV5FinalM3_exists_28_of_30_uncond` (`visited=54217`) — discharges all 28 non-Clause-6 fields of `SwarmV5TubedCapsPackage m2.S3'` on `#66`'s exact unamended spec.
  - **Full 30/30 Clause-6 Closer**: `swarmV5FinalM3_exists_of_repairedFill` (`visited=54696`) — constructs literal `SwarmV5TubedCapsPackage m2.S3'` (all 30 fields) from `(fb, pre, m2)` + `SwarmV5FinalM2SymFillRepaired fb pre m2`, plus M4 bridge `swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired` (`visited=60746`).
  - **Simultaneous Unconditional Habitability Witness (`CLAUDE_LEAD_MSG_06.md` §1)**: `swarmV5FinalM3_exists_base_m1_m2_repaired` (`visited=60834`, **0 extra hypotheses**) inhabits `(fb : SwarmV5FinalBase η_fill P A, pre : SwarmV5FinalM1Pre fb, m2 : SwarmV5FinalM2 fb pre, rep : SwarmV5FinalM2SymFillRepaired fb pre m2)`.
- **Non-vacuity / Habitability Status (`CLAUDE_LEAD_MSG_06.md` §1)**:
  - `(fb, pre)`: unconditionally inhabited by `#66`'s gated `Poincare4DModern.Core.swarmV5Final_exists_base_and_m1` (`visited=59704`, 0 extra hypotheses).
  - `(fb, pre, m2)` on frozen `SwarmV5FinalM2`: unconditionally inhabited by `#69`'s `SwarmV5FinalM2_04_FinalM2Closer4D.swarmV5FinalM2_exists_base_m1_m2` (while universal `SwarmV5FinalM2Hyp` for arbitrary `pre` is obstructed at `northPoleS2` per `#69`'s `01B` and `#67`).
  - `(fb, pre, m2, rep)` with `SwarmV5FinalM2SymFillRepaired`: unconditionally inhabited by `swarmV5FinalM3_exists_base_m1_m2_repaired` (`visited=60834`, 0 extra hypotheses), combining `#20 v5`'s `Part6C2a`, `#69`'s `04B` reparameterization + Step 0 + Stage 1 + Stage 2 + `Part2C0c3`, and `#70`'s Amendment-A1 `swarmV5FinalM2_A1_exists_epsMax_stability`.
  - Universal `SwarmV5FinalM3Hyp` on unamended `SwarmV5FinalM2`: blocked strictly on Type-SU/SS of fields #29–30 by the two verified seam bugs in frozen `02A:753-784` (§3 below).
- **Hygiene**:
  - Every `.lean` file is strictly `< 900` lines (max `871`, total `8,791` lines across 15 files).
  - `git diff --name-only` is **empty** (zero tracked or frozen files modified).
  - `Accept/*` and `Final/*` are **untouched** (awaiting coordinator confirmation per `CLAUDE_LEAD_MSG_07.md` §2).
  - Zero occurrences of forbidden proof-escape tokens (`sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`) across all 15 files.
  - Note on `06_UncondBridge4D` build: Lake re-compiled 4 sibling `#69` modules (`SwarmV5FinalM2_04B1`, `04B2`, `04B`, `04`) because their on-disk `.lean` mtimes were newer than existing `.olean`s; zero sibling files were modified by `#68`.

---

## 1. Module Manifest (15 Files, All `< 900` Lines)

| # | File (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_*`) | Lines | SHA-256 | Role |
| :-: | :-- | --: | :-- | :-- |
| 1 | `01_TopDownSkeleton4D.lean` | 684 | `688f2419a6bd7e20be727cfa8bc42b9e39363efb8613dffccfa58aff61b637f9` | Phase 1 floor: `SwarmV5FinalM3Sublemmas`, 30-field assembly, `of_sublemmas`, `m4_of_M2_and_sublemmas` |
| 2 | `02_SeamGapWitness4D.lean` | 315 | `92fd7ea52e9ec493714dbf36de89442d307b301a2472a1c45cfd108fb3166c2a` | Zero-headroom counterexample (`etaFill_zero_headroom_symScale`), `fineFill_starUnion_ok`, `SwarmV5FinalM2SymFillRepaired` |
| 3 | `03_StabilityAndHitSetup4D.lean` | 777 | `b5367a0a466095d52beec8e7ab825ddfe5e3b6ce0fbc5dcb3dd85bc00e8aa8bf` | Equator-safe global disc-sphere constant-pushoff stability, pole avoidance, finite hit lists, `hit_avoid_bodyObs` |
| 4 | `03B_SegmentDodging2D.lean` | 491 | `bcf060e78d1aba93d94895ad6893aa02e2a0b71d496b689e6510cffecd2f7e1d` | Compactly supported 2D segment-dodging diffeo `exists_dodge_diffeo`, `SwarmV5FinalM3Thinned28`, thinned 30-field builder |
| 5 | `04A_FillUpgrade4D.lean` | 852 | `90aa6394f680db24d0a10780f52c914d73975f402908b76bd4d9fc1bcbbc965d` | Punctured-sphere curve-to-stereo homotopy, `upgrade_sym_sym_fill`, `upgrade_sym_disc_fill`, `swap_whitneySegLoop_disc` |
| 6 | `04B1_GlobalVoronoiArcs4D.lean` | 617 | `95edfb135fe64d2115918c7485606334896a6407d10ebda362c50a84924c4340` | Global Voronoi open-set separation & disjoint arc plan `SwarmV5FinalM3GlobalArcPlan` |
| 7 | `04B2a0_LocalThinAndGlue4D.lean` | 401 | `7d8db15ea846b1f9c4293a641785be83a35b36686cc2d7265837d30e8f27d287` | `bij_fderiv_of_inv`, generic `InnerCapInv` bounds, smooth local fiber thinning, `swarmW07SqWide` sub-disc gluing |
| 8 | `04B2a_ConfinedPipeStep4D.lean` | 623 | `dfc6e36c1151d4fe9ba03e672cd59046021cacf116a9265abe265b9bcd55f9b9` | Sub-disc-confined black-box single clean pipe step `confined_pipe_step` (zero leak to `{1/2 <= norm x}`) |
| 9 | `04B2_CapPipingAndClearance4D.lean` | 871 | `94dec0cf31304177d744968b73c3ea9a6998ec5b22ccbfaad03c314e2aa210cb` | Iterated per-cap piping (`pipe_single_cap`), compact `C_avoid`, central normal-fiber thinning clearing all `W' l` |
| 10 | `04B3a_StabilityData4D.lean` | 692 | `7fac57395a568871099c488ba5dfe33411d3938e9c7c56cf4fc1bab358b0438d` | Canonical `InnerSign` (`+-1`), local-chart transversality, `NearU`/`NearS` finiteness, `SwarmV5FinalM3StabData` |
| 11 | `04B3_TransversalityAnd28of304D.lean` | 481 | `8e5465417bd6eb0c9d1c8a4e31b7453d955bdb4f3797b76f2219c378c7570366` | Full 3x3-zone `cap_transverse`, `toThinned28`, unconditional `swarmV5FinalM3_exists_28_of_30_uncond` |
| 12 | `05A_DodgeAndTolerances4D.lean` | 646 | `4b4869b572a1a38b0388e76d5402471dac5e284f9b2016a8f6551ff0ef044118` | Synchronized dodge diffeo `ψ k b` (fixing `USegSet` & `SU` nhds), folded `04A` tolerances, `fill_SU` & `fill_SS` |
| 13 | `05B_PairTagAndFibers4D.lean` | 775 | `814169cfe38d40eb45723b22f2a3aacacf1b59d61cbbb21564bb1455d8956f76` | Disjoint `PairTag` (`uu`/`su`/`us`/`ss`), generic `partition_involution`, unified `fiber_su`, `fiber_us`, `fiber_ss` |
| 14 | `05_Clause6AndFinalCloser4D.lean` | 302 | `904f8a81800a662625cb033836b5eb12b41b83dced60f5771beb11894a1143fa` | Verbatim `uu` + `05B` fibers -> `distinct_pair_fill`, `self_pair_fill`, `exists_of_repairedFill`, `m4_..._of_M2_repaired` |
| 15 | `06_UncondBridge4D.lean` | 264 | `ee4a6f6ecff082bb4e23e391ba27244f5a4fea2e6427839d511b9e1ea9f506a1` | Unconditional `exists_base_m1_m2_repaired` & literal `swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon` |
| | **Total** | **8,791** | | Max single file: **871 lines** (`< 900`) |

---

## 2. Complete 30-Field Audit of `SwarmV5TubedCapsPackage m2.S3'`

| Fields | Name(s) | Status on Frozen `(fb, pre, m2)` | Status under `SwarmV5FinalM2SymFillRepaired` / `06` |
| :-: | :-- | :-- | :-- |
| #1–#2 | `capA`, `capB` (`SmoothCap4D` with `disc`, `bij_fderiv`, `open_disj_bdy`) | **PROVED UNCONDITIONAL** (`04B3` + `03B`) | **PROVED UNCONDITIONAL** (`06`) |
| #3–#4 | `capA_int_disj_core`, `capB_int_disj_core` | **PROVED UNCONDITIONAL** (`04B3` + `03B`) | **PROVED UNCONDITIONAL** (`06`) |
| #5–#6 | `transverse_small`, `transverse_lf` | **PROVED UNCONDITIONAL** (`04B3` + `03B` star-union3) | **PROVED UNCONDITIONAL** (`06`) |
| #7–#16 | `meridian{A,B}_raw`, `_raw_core_eq`, `_tubed`, `_dual_tube`, `_tubed_clear` | **PROVED UNCONDITIONAL** (`fb.U` passthrough) | **PROVED UNCONDITIONAL** (`06`) |
| #17–#18 | `capA_outer_eq`, `capB_outer_eq` | **PROVED UNCONDITIONAL** (`04B2` + `04B3`) | **PROVED UNCONDITIONAL** (`06`) |
| #19–#23 | `added`, `cap_cases`, `added_foreign_body`, `added_puncture`, `added_outer_meridian` | **PROVED UNCONDITIONAL** (`04B2a` confined pipe + `03B`) | **PROVED UNCONDITIONAL** (`06`) |
| #24–#25 | `capA_whitney_clear`, `capB_whitney_clear` | **PROVED UNCONDITIONAL** (`04B2` central thinning) | **PROVED UNCONDITIONAL** (`06`) |
| #26–#27 | `capA_collar_clear`, `capB_collar_clear` | **PROVED UNCONDITIONAL** (`04B2` + `03B`) | **PROVED UNCONDITIONAL** (`06`) |
| #28 | `cap_transverse` (mutual & self, all 3x3 zones) | **PROVED UNCONDITIONAL** (`04B3`) | **PROVED UNCONDITIONAL** (`06`) |
| #29 | `distinct_pair_fill` | **Type-UU** unconditional; Type-SU/US/SS blocked by Bugs A & B (§3) | **PROVED** (`05`, unconditional via `06`) |
| #30 | `self_pair_fill` | **Type-UU** unconditional; Type-SU/US/SS blocked by Bugs A & B (§3) | **PROVED** (`05`, unconditional via `06`) |

---

## 3. Seam Audit on Frozen `SwarmV5FinalM2` (`02A_UnifiedSpec4D.lean:753-784`)

Two verified seam bugs in frozen `SwarmV5FinalM2.sym_pair_fill_U` (`02A:753-766`) and `sym_pair_fill_sym` (`02A:767-784`) block Type-SU/SS of fields #29–30 for arbitrary unamended `m2`:

1. **Bug A — Zero `η_fill` chaining headroom (`02A:766, 784`)**:
   - Filling discs `D` are certified only at `HasControlDiameter r η_fill (Set.range D)` for arbitrary curves `γS` / `γ1, γ2` in `SphereS2 \ {symHitPole}`. Deforming `γ` to the stereographic straight segment required by `whitneySegLoop` appends a homotopy inside `Set.range (m2.sym k).sphere.framing`, leaving zero chaining headroom below `η_fill` (witnessed by `swarmV5FinalM3_etaFill_zero_headroom_symScale`, `visited=19466`).
   - **Patch (1 line per field)**: `HasControlDiameter r η_fill (Set.range D)` -> `HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D)` (`= chainControlRadius η_fill 3 _`, verified sufficient by `swarmV5FinalM3_fineFill_starUnion_ok`, `visited=13684`).
2. **Bug B — `northPoleS2` orientation jump of `swarmV5SphereCoreAt` (`02A:759-760, 773-776`)**:
   - `sphereReflectTo u` has `det = +1` at `u = northPoleS2` and `det = -1` for all `u ≠ northPoleS2`, disagreeing with the orientation-consistent smooth chart `sphereLocalCoreMap4D` used after piping.
   - **Patch (1 line per field)**: `swarmV5SphereCoreAt (sym k).sphere q` at `0` -> `sphereLocalCoreMap4D (sym k).sphere q` at `sphereLocalCoord4D q`.

Formalized as `SwarmV5FinalM2SymFillRepaired fb pre m2` (`02_SeamGapWitness4D.lean:255-306`), adopted verbatim as Amendment A1 (`SwarmV5FinalM2_A1`) per `CLAUDE_LEAD_MSG_07.md` §1, and unconditionally inhabited alongside frozen `SwarmV5FinalM2` in `06_UncondBridge4D.lean`.

---

## 4. Verbatim Root-Gate Logs (`coord_lead/tools/gate_file.sh`, 14/14 PASS)

All 14 gated theorems exited `0` with `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, zero warnings, and strictly standard axioms `[propext, Quot.sound, Classical.choice]`:

| Module | Theorem (`Poincare4DModern.Core.*`) | `visited` | Exit |
| :-- | :-- | --: | :-: |
| `06` | **`swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon`** (`0` hyps!) | **61,781** | 0 |
| `06` | **`swarmV5FinalM3_exists_base_m1_m2_repaired`** (`0` hyps!) | **60,834** | 0 |
| `05` | **`swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired`** | **60,746** | 0 |
| `01` | `swarmV5FinalM3_m4_of_M2_and_sublemmas` | 60,247 | 0 |
| `05` | **`swarmV5FinalM3_exists_of_repairedFill`** (30/30 fields) | **54,696** | 0 |
| `04B3` | **`swarmV5FinalM3_exists_28_of_30_uncond`** (28/30 unconditional) | **54,217** | 0 |
| `04B2` | `swarmV5FinalM3_pipe_single_cap` | 53,221 | 0 |
| `04B1` | `swarmV5FinalM3_exists_global_arc_plan` | 53,215 | 0 |
| `01` | `swarmV5FinalM3_of_sublemmas` | 52,217 | 0 |
| `04B2a` | `swarmV5FinalM3_confined_pipe_step` | 39,963 | 0 |
| `04A` | `swarmV5FinalM3_upgrade_sym_disc_fill` | 30,398 | 0 |
| `04A` | `swarmV5FinalM3_upgrade_sym_sym_fill` | 30,235 | 0 |
| `02` | `swarmV5FinalM3_etaFill_zero_headroom_symScale` | 19,466 | 0 |
| `02` | `swarmV5FinalM3_fineFill_starUnion_ok` | 13,684 | 0 |

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_06_UncondBridge4D.lean 02:51:09Z sha256=ee4a6f6ecff082bb4e23e391ba27244f5a4fea2e6427839d511b9e1ea9f506a1
WALK root=Poincare4DModern.Core.swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon visited=61781
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon : Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon
exit=0 02:51:21Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_06_UncondBridge4D.lean 02:51:09Z sha256=ee4a6f6ecff082bb4e23e391ba27244f5a4fea2e6427839d511b9e1ea9f506a1
WALK root=Poincare4DModern.Core.swarmV5FinalM3_exists_base_m1_m2_repaired visited=60834
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:20Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_05_Clause6AndFinalCloser4D.lean 02:49:51Z sha256=904f8a81800a662625cb033836b5eb12b41b83dced60f5771beb11894a1143fa
WALK root=Poincare4DModern.Core.swarmV5FinalM3_exists_of_repairedFill visited=54696
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:50:00Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_05_Clause6AndFinalCloser4D.lean 02:50:00Z sha256=904f8a81800a662625cb033836b5eb12b41b83dced60f5771beb11894a1143fa
WALK root=Poincare4DModern.Core.swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired visited=60746
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired : Poincare4DModern.Core.SwarmV5FinalM2RepairedHyp →
  Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon
exit=0 02:50:10Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_04B3_TransversalityAnd28of304D.lean 02:50:03Z sha256=8e5465417bd6eb0c9d1c8a4e31b7453d955bdb4f3797b76f2219c378c7570366
WALK root=Poincare4DModern.Core.swarmV5FinalM3_exists_28_of_30_uncond visited=54217
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:50:10Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_04B2_CapPipingAndClearance4D.lean 02:51:34Z sha256=94dec0cf31304177d744968b73c3ea9a6998ec5b22ccbfaad03c314e2aa210cb
WALK root=Poincare4DModern.Core.swarmV5FinalM3_pipe_single_cap visited=53221
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:50Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_04B2a_ConfinedPipeStep4D.lean 02:51:32Z sha256=dfc6e36c1151d4fe9ba03e672cd59046021cacf116a9265abe265b9bcd55f9b9
WALK root=Poincare4DModern.Core.swarmV5FinalM3_confined_pipe_step visited=39963
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:48Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_04B1_GlobalVoronoiArcs4D.lean 02:51:21Z sha256=95edfb135fe64d2115918c7485606334896a6407d10ebda362c50a84924c4340
WALK root=Poincare4DModern.Core.swarmV5FinalM3_exists_global_arc_plan visited=53215
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:35Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_04A_FillUpgrade4D.lean 02:51:17Z sha256=90aa6394f680db24d0a10780f52c914d73975f402908b76bd4d9fc1bcbbc965d
WALK root=Poincare4DModern.Core.swarmV5FinalM3_upgrade_sym_sym_fill visited=30235
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:32Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_04A_FillUpgrade4D.lean 02:51:20Z sha256=90aa6394f680db24d0a10780f52c914d73975f402908b76bd4d9fc1bcbbc965d
WALK root=Poincare4DModern.Core.swarmV5FinalM3_upgrade_sym_disc_fill visited=30398
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:34Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_02_SeamGapWitness4D.lean 02:51:09Z sha256=92fd7ea52e9ec493714dbf36de89442d307b301a2472a1c45cfd108fb3166c2a
WALK root=Poincare4DModern.Core.swarmV5FinalM3_etaFill_zero_headroom_symScale visited=19466
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:13Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_02_SeamGapWitness4D.lean 02:51:13Z sha256=92fd7ea52e9ec493714dbf36de89442d307b301a2472a1c45cfd108fb3166c2a
WALK root=Poincare4DModern.Core.swarmV5FinalM3_fineFill_starUnion_ok visited=13684
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 02:51:17Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_01_TopDownSkeleton4D.lean 00:14:59Z sha256=688f2419a6bd7e20be727cfa8bc42b9e39363efb8613dffccfa58aff61b637f9
WALK root=Poincare4DModern.Core.swarmV5FinalM3_of_sublemmas visited=52217
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 00:15:18Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3_01_TopDownSkeleton4D.lean 00:15:18Z sha256=688f2419a6bd7e20be727cfa8bc42b9e39363efb8613dffccfa58aff61b637f9
WALK root=Poincare4DModern.Core.swarmV5FinalM3_m4_of_M2_and_sublemmas visited=60247
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 00:15:43Z
```
