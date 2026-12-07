# Frontier #3 Obligation 2B — Geometric Producer & Pure-Stage1 Closer Report (`SwarmTorusRound2Prod`)

- **Worker**: AGY #46
- **Exclusive Write Domain**:
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction.lean`
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate.lean`
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine.lean`
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation.lean`
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer.lean`
  - `coord_lead/W2/P1A/SWARM_TORUS_ROUND2PROD_REPORT.md`
- **Target**: `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon`
- **Build & Gate Status**: **5/5 modules built cleanly (0 errors, 0 file-local warnings, 0 forbidden tokens)**; **16/16 `gate_file.sh` kernel gates PASSED** (`sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`, strictly `[propext, Quot.sound, Classical.choice]`).

---

## 1. Executive Summary & Formal Obstruction Audit of AGY #33

### 1.1 Critical Formal Discovery: AGY #33's `SwarmTwoRoundCoreUpdateData` Is Provably Empty for Non-Clean `S1`

Before building the Round-1/Round-2 geometric producer, we audited the exact interfaces in hot `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean` (AGY #33 v2) and discovered a **formal geometric obstruction**:

- In AGY #33's `SwarmTwoRoundCoreUpdateData` and `SwarmTwoRoundStage1Stage2CapBData`, the Round-2 core clearance fields (`hTor_clear_core` / `hTor_clear`) require every lifted Stage-1 parallel Clifford torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` to be disjoint from `Qv.swarmClosedTorusCarrier k`.
- In Module `01A`, we proved **unconditionally** (`swarm_round2Prod_parTorus_hits_closedTorusCarrier`, `swarm_round2Prod_coreUpdate_empty_of_parTorus`, `swarm_round2Prod_stage1Stage2CapB_empty_of_parTorus`) that whenever `S1` has **even a single `.parallelTorus` puncture** `(l, j)`:
  - Evaluating `(S1.t l).torusMap j` at `torusBasisAMap p₀` hits `Qv.swarmClosedTorusCarrier k` directly.
  - Consequently, `IsEmpty (SwarmTwoRoundCoreUpdateData S2)` and `IsEmpty (SwarmTwoRoundStage1Stage2CapBData Qv hLift)` hold unconditionally!
  - Therefore AGY #33's `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery` cannot be inhabited for any non-clean `S1` (any `S1` with at least one `.parallelTorus` puncture).

### 1.2 Exact-Neck & Exact `w 1 = 0` Slab Resolution (Bug-Free Replacement Architecture)

To eliminate this vacuity cleanly without touching any frozen/sibling file, we constructed the complete **5-module exact-dual pipeline** (`01A` → `01B` → `02` → `03` → `04`) closing directly via hot `swarm_twoRound_torus_v4_canon_of_disjoint_spheres`:

1. **Exact Contraction Sphere Core (`01A`)**: At fixed `η = 1 / 16`, `exists_swarmRound2_exact_contraction_of_capB` builds a smooth contraction sphere `D : SwarmGuideContractionSphere Qv k η_sph` whose **exact** 2D core is `swarmRound2ExactSphereCore Qv k M_B` (the exact contraction neck core union the two parallel B-cap sheets at `swarmContractionOffset s = (±1/2, 0)`), rather than the over-broad 4D `swarmClosedTorusCarrier k`.
2. **Exact `w 1 = 0` Outer Half-Collar Slab Clearance (`01B`)**: Every scaled offset `t • swarmContractionOffset s` (`t ∈ [0, 1]`) lies inside the 3D slice `swarmRound2W1ZeroSlab := {p | (p.2 : Euc 2) 1 = 0}`, where `‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = 63 / 64`. In contrast, every lifted parallel Clifford torus (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) satisfies `63 / 64 < ‖euc4FstCLM w‖` and `‖snd‖ < ‖fst‖`. Hence **every** lifted parallel Clifford torus is unconditionally disjoint from **all** contraction necks AND **all** outer half-collar `w 1 = 0` slabs (`k = l` and `k ≠ l`!). Combined with `SmoothCap4D.exists_thinHalfCollar_slab_avoids_closed`, our satisfiable `SwarmRound2ExactCoreUpdateData S2` only requires clearance from `swarmRound2ExactDualCore Qv k (M_B k)` (contraction neck ∪ outer half-collar `w 1 = 0` slab ∪ 2D core `M_B.disc.core`).
3. **Round-1 Multi-Puncture Stage-2 Tubing Engine (`02`)**: Proves automatic 4D normal-framing injectivity on punctured caps from pure 2D core injectivity (`SmoothCap4D.exists_thinNormal_injOn_punctured`), and wires `Close3_01_NeckGlue.exists_close3_glued_parTorus_family` to turn multi-puncture routed subcaps (`SwarmRound2CapPunctureRoute`, `SwarmRound2RoutedStage2Spec`) into a genuine `SwarmTwoRoundBranchResolution` (`swarm_round2Prod_branchResolution_of_routedCaps`).
4. **Round-2 Exact-Dual Ambient Diffeomorphism & Guided-Arc Push-Off Engine (`03`)**: Reduces parallel-torus and route-envelope exact-dual clearance to pure 2D core/neck checks (`swarm_round2Prod_parTorus_clear_exactDual_of_core_clear`, `swarm_round2Prod_route_env_clear_exactDual_of_neck_and_core`), lifts ambient top-cap/B-cap diffeomorphisms (`Φ_AA, Φ_AB, Φ_BA, Φ_BB, Ψ_B`) into `(S2', M_B', D_round2)` (`swarm_round2Prod_exactCoreUpdate_of_diffeos`), and wraps `BKKPR17_18PushDownAndTube4D.exists_guidingArcPushDiffeo` into boundary- and half-collar-preserving cap push-offs (`swarm_round2Prod_cap_push_point_along_arc`, `swarm_round2Prod_capB_push_point_preserving_halfCollar`).
5. **Flagship Closers & Pure-Stage1 Reductions (`04`)**: Certifies the canonical original B-caps (`swarm_round2Prod_canonical_capB_valid`), proves an **unconditional** clean-Whitney closer (`swarm_round2Prod_torus_v4_canon_of_cleanWhitney`), proves a **pure-Stage1 embedded-subcap closer** with zero `hStage2`, zero pre-base budget, and zero external `D`/`M_B` (`swarm_torus_v4_canon_of_pure_stage1_embedded_only`), and exports the bug-free two-round flagship closers (`swarm_round2Prod_torus_v4_canon_of_exact_twoRound`, `swarm_round2Prod_torus_v4_canon_of_routed_stage1_and_diffeos`, `swarm_torus_v4_canon_of_pure_stage1_only`).

---

## 2. Deliverable File Inventory & Cryptographic Hashes

| Module | File | Lines | Bytes | `.olean` | SHA-256 |
| :--- | :--- | ---: | ---: | ---: | :--- |
| `01A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction.lean` | 2,159 | 148,691 | 9.0M | `4a01cb9f4208497e8e39c282a65b2344bf034cb160fd328f72a80bf2bd6e9536` |
| `01B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate.lean` | 1,176 | 75,349 | 5.6M | `afa9d943139d3e64ac3261f993fc9ce73f5bf26ca97c25b28d2aa1ff8d5454e9` |
| `02` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine.lean` | 977 | 61,766 | 16M | `1141e32ec7d04ba6d559a293c1e1e5725425634247f7565ad3898472d8fd2b7b` |
| `03` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation.lean` | 540 | 33,997 | 1.7M | `8512000bdbe30e3a429ee47d3a993bd3a52562be7c124dbfbc4e4bd0ee9cf33d` |
| `04` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer.lean` | 574 | 36,709 | 3.8M | `78c475e012a57a940d24ec2464c92b522599d7d82e920938c56f650007e4a9ba` |
| **Total** | **5 modular Lean 4 files** | **5,426** | **356,512** | **36.1M** | — |

---

## 3. Theorem & Definition Inventory

### Module `01A`: `BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction.lean`
- `swarm_round2Prod_parTorus_hits_closedTorusCarrier`: Any lifted parallel Clifford torus `(S1.t l).torusMap j` hits `Qv.swarmClosedTorusCarrier k` at `torusBasisAMap p₀`.
- `swarm_round2Prod_coreUpdate_empty_of_parTorus`: If `S1.isParTorus l j`, then `IsEmpty (SwarmTwoRoundCoreUpdateData S2)`.
- `swarm_round2Prod_stage1Stage2CapB_empty_of_parTorus`: If `S1.isParTorus l j`, then `IsEmpty (SwarmTwoRoundStage1Stage2CapBData Qv hLift)`.
- `swarmRound2ExactSphereCore`: Exact 2D core of the contraction sphere (`neckCore ∪ sheet+ ∪ sheet-`).
- `exists_swarmRound2_exact_contraction_of_capB`: Builds `D : SwarmGuideContractionSphere Qv k η_sph` from any `M_B` matching `swarmModelMeridianB.framing` on `{1/2 ≤ ‖u‖}` with `Set.range D.sphere.core = swarmRound2ExactSphereCore Qv k M_B`.

### Module `01B`: `BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate.lean`
- `swarmRound2W1ZeroSlab`, `swarmRound2ModelExactNeck`, `swarmRound2ModelExactNeckAndSlab`, `swarmRound2ExactDualCore`: Exact geometric definitions for the contraction neck, outer half-collar `w 1 = 0` slab, and exact dual core.
- `swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks`: Unconditional disjointness of every lifted parallel torus (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) from every exact contraction neck (`k = l` and `k ≠ l`).
- `swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab`: Unconditional disjointness of every lifted parallel torus from every outer half-collar `w 1 = 0` slab of `M_B k`.
- `SmoothCap4D.exists_thinHalfCollar_slab_avoids_closed`: Thins `M_B` inside `{‖u‖ < 1/2}` along `swarmRound2W1ZeroSlab` (preserving outer half-collar, 2D core, and `doublePoints`) so both parallel sheets `swarmContractionOffset s` avoid any closed set `Z` disjoint from the outer `w 1 = 0` slab and 2D core.
- `SwarmRound2ExactCoreUpdateData` (+ `.ofExistingTopCaps`): Satisfiable exact-dual replacement of AGY #33's `SwarmTwoRoundCoreUpdateData`.
- `swarm_round2Prod_replaceTopCaps_and_exactContraction`: Thins top caps + B-caps and constructs exact contraction spheres `D_round2 k` disjoint from all Stage-1 tori and all Stage-2 carriers.
- `swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate`, `swarm_round2Prod_torus_v4_canon_of_exact_punctured_resolution_direct`: Exact-dual reductions to `P1AStage4TorusAttachments_v4_canon`.

### Module `02`: `BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine.lean`
- `SmoothCap4D.exists_thinNormal_injOn_punctured`: Pure 2D core injectivity `Set.InjOn C.disc.core K_base` automatically implies global 4D normal-framing injectivity on `K_base × D²` after sufficient normal thinning.
- `r2p_seam_open_of_close3`: Openness of the `Close3_01_NeckGlue` seam image.
- `SwarmRound2CapPunctureRoute`, `swarm_round2Prod_punctured_capBranch_of_routes`: Multi-puncture Stage-2 cap-tubing producer invoking `Close3_01_NeckGlue.exists_close3_glued_parTorus_family` to assemble `SwarmTwoRoundPuncturedCapBranch`.
- `SwarmRound2CapRouteChoice` (+ `.realize`), `SwarmRound2RoutedStage2Spec`, `swarm_round2Prod_branchResolution_of_routedCaps`: Assembles a complete `SwarmTwoRoundBranchResolution S1 η_branch` from per-subcap route specs (either `.embedded` or `.routed`).

### Module `03`: `BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation.lean`
- `swarm_round2Prod_parTorus_clear_exactDual_of_core_clear`: Reduces parallel-torus clearance of `swarmRound2ExactDualCore Qv k M_B` to pure 2D core clearance `Disjoint T (Set.range M_B.disc.core)` (neck + outer `w 1 = 0` slab discharged automatically!).
- `swarm_round2Prod_route_env_clear_exactDual_of_neck_and_core`: Reduces routed body/open-cap envelope clearance to neck/slab clearance of the subcap/guide tubes plus 2D core clearance.
- `swarm_round2Prod_exactDualCore_of_diffeo_eq`: Characterizes `swarmRound2ExactDualCore Qv k (M_B.mapDiffeoRel Ψ_B ...)` when `Ψ_B` fixes the outer half-collar `{1/2 ≤ ‖p.1‖}` pointwise.
- `swarm_round2Prod_exactCoreUpdate_of_diffeos`: Satisfiable exact-dual replacement of AGY #33's `swarm_twoRound_replaceTopCaps_of_diffeos`, returning `(S2', M_B', D_round2)` with `Set.range (D_round2 k).sphere.core = swarmRound2ExactSphereCore Qv k (M_B' k)`.
- `swarm_round2Prod_compose_diffeos`, `swarm_round2Prod_cap_push_point_along_arc`, `swarm_round2Prod_capB_push_point_preserving_halfCollar`: Finite composition and guided-arc ambient diffeomorphism push-off wrappers over `BKKPR17_18PushDownAndTube4D.exists_guidingArcPushDiffeo`.

### Module `04`: `BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer.lean`
- `swarm_round2Prod_canonical_capB_valid`: Unconditionally certifies collar matching, control diameter, outer-collar clearance, and Whitney-core clearance of `Qv.capSmooth k B` at `stage4TwoRoundEta_v4 η_fill`.
- `SwarmRound2PureStage1EmbeddedData`, `swarm_torus_v4_canon_of_pure_stage1_embedded_only`: Pure-Stage1 closer for embedded Stage-1 parallel subcaps clearing `swarmRound2ExactDualCore Qv k (Qv.capSmooth k B)` — with **zero** `hStage2`, **zero** pre-base budget, and **zero** externally supplied `D` or `M_B`.
- `swarm_round2Prod_torus_v4_canon_of_cleanWhitney`: **Unconditional** closure of `P1AStage4TorusAttachments_v4_canon` in the clean-Whitney regime via hot `SwarmTorusDirectV4_CleanAndPairing.swarm_directV4_torus_of_cleanWhitney`.
- `swarm_round2Prod_torus_v4_canon_of_exact_twoRound`: Bug-free, satisfiable replacement of AGY #33's `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery` integrating `swarm_twoRound_combined_filled_and_fresh_tori`.
- `swarm_round2Prod_torus_v4_canon_of_routed_stage1_and_diffeos`, `swarm_torus_v4_canon_of_pure_stage1_only`: Full 4-module pipeline wiring `swarm_twoRound_combined_filled_and_fresh_tori` + `hStage1` + `SwarmRound2RoutedStage2Spec` + `SwarmRound2ExactCoreUpdateData` → `P1AStage4TorusAttachments_v4_canon`.

---

## 4. Hygiene, `#print axioms`, & Verbatim Kernel Gate Results (16/16 PASS)

### 4.1 Hygiene & Forbidden-Token Checks
- **Regex scan** (`sorry|admit|axiom |unsafe |partial |instance |local instance |scoped instance ` across `Poincare4DModern/Core/*SwarmTorusRound2Prod_*.lean`): **0 matches**.
- **`git diff --name-only`**: **empty** (0 tracked files modified outside exclusive write domain).
- **File-local compiler warnings across all 5 modules**: **0 warnings**.
- **All 27 `#print axioms` statements across Modules `01A`, `01B`, `02`, `03`, `04`**: strictly `[propext, Classical.choice, Quot.sound]`.

### 4.2 Verbatim `gate_file.sh` Kernel-Walker Results (16/16 PASS)

Command template:
`GATE_SCRATCH=/tmp/gate_torus_round2prod coord_lead/tools/gate_file.sh Poincare4DModern/Core/<file> Poincare4DModern.Core.<root> .lake/build/lib/lean`

```text
-- Module 01A (sha256=4a01cb9f4208497e8e39c282a65b2344bf034cb160fd328f72a80bf2bd6e9536)
WALK root=Poincare4DModern.Core.swarm_round2Prod_coreUpdate_empty_of_parTorus visited=53549
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_stage1Stage2CapB_empty_of_parTorus visited=53549
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.exists_swarmRound2_exact_contraction_of_capB visited=50396
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

-- Module 01B (sha256=afa9d943139d3e64ac3261f993fc9ce73f5bf26ca97c25b28d2aa1ff8d5454e9)
WALK root=Poincare4DModern.Core.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab visited=49691
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.SmoothCap4D.exists_thinHalfCollar_slab_avoids_closed visited=36143
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_replaceTopCaps_and_exactContraction visited=54778
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate visited=56089
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

-- Module 02 (sha256=1141e32ec7d04ba6d559a293c1e1e5725425634247f7565ad3898472d8fd2b7b)
WALK root=Poincare4DModern.Core.SmoothCap4D.exists_thinNormal_injOn_punctured visited=36113
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_punctured_capBranch_of_routes visited=50632
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_branchResolution_of_routedCaps visited=54399
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

-- Module 03 (sha256=8512000bdbe30e3a429ee47d3a993bd3a52562be7c124dbfbc4e4bd0ee9cf33d)
WALK root=Poincare4DModern.Core.swarm_round2Prod_exactCoreUpdate_of_diffeos visited=54833
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_capB_push_point_preserving_halfCollar visited=48975
WALK axioms=[Quot.sound, propext, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

-- Module 04 (sha256=78c475e012a57a940d24ec2464c92b522599d7d82e920938c56f650007e4a9ba)
WALK root=Poincare4DModern.Core.swarm_torus_v4_canon_of_pure_stage1_embedded_only visited=56090
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_torus_v4_canon_of_cleanWhitney visited=56336
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_round2Prod_torus_v4_canon_of_exact_twoRound visited=56507
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0

WALK root=Poincare4DModern.Core.swarm_torus_v4_canon_of_pure_stage1_only visited=56916
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0
```

---

## 5. Honest Residual Accounting for Unconditional `P1AStage4TorusAttachments_v4_canon`

### Closed Unconditionally / Pure-Stage1
- **Clean-Whitney regime** (`∀ k, Qv.Q.whitneyBad k = ∅`): closed **unconditionally** (`swarm_round2Prod_torus_v4_canon_of_cleanWhitney`).
- **Embedded Stage-1 subcap regime** clearing `swarmRound2ExactDualCore Qv k (Qv.capSmooth k B)`: closed from **pure Stage-1 data only** with zero `hStage2`, zero pre-base budget, and zero external contraction spheres/B-caps (`swarm_torus_v4_canon_of_pure_stage1_embedded_only`).
- **Vacuity eliminated**: Replaced AGY #33's provably-empty `SwarmTwoRoundCoreUpdateData` / `SwarmTwoRoundStage1Stage2CapBData` with our satisfiable exact-neck + exact `w 1 = 0` slab contraction engine (`01A` + `01B`), multi-puncture `Close3_01_NeckGlue` tubing engine (`02`), and ambient diffeomorphism separation engine (`03`).

### Remaining Geometric Producers for Unconditional `P1AStage4TorusAttachments_v4_canon`
In the general non-clean, non-embedded regime, `swarm_torus_v4_canon_of_pure_stage1_only` / `swarm_round2Prod_torus_v4_canon_of_exact_twoRound` reduce `P1AStage4TorusAttachments_v4_canon` (with zero pre-base budget and zero vacuity) to two concrete 4D geometric inputs:

1. **Obligation 1 (`hStage1`)**: Producing `S1 : SwarmTorusStage1NeckHandoff Qv hLift` with parallel-torus offsets strictly inside the extracted threshold `ε` (owned by sibling Frontier #3 workers #13 v2, #31 v3, #32 v4, #34 v2).
2. **Obligation 2B Low-Level 4D Geometric Producer (BKKPR Prop. 16.2 Steps 2 & 4)**: Given `(ε, S1, F, pair, Z_fill, hFill, hFresh)` from `swarm_twoRound_combined_filled_and_fresh_tori`:
   - Smoothly approximating / general-positioning the continuous filling discs `D : C(ClosedD2, M)` inside `Z_fill` to build disjoint embedded smooth 4D guide-box charts `SwarmRound2CapPunctureRoute` (`E_j : close3GuideBox → M`) routing paired double points `C'_a ∩ C'_b` into fresh parallel Clifford tori allocated by `hFresh` (`SwarmRound2RoutedStage2Spec`), and
   - Constructing the Round-2 ambient diffeomorphisms (`Φ_AA, Φ_AB, Φ_BA, Φ_BB, Ψ_B`) — or iterated guided-arc push-offs via `swarm_round2Prod_cap_push_point_along_arc` and `swarm_round2Prod_capB_push_point_preserving_halfCollar` — separating Round-2 top-cap 2D cores from Stage-2 bodies and `swarmRound2ExactDualCore Qv k (M_B k)` to inhabit `SwarmRound2ExactCoreUpdateData S2_r1`.
