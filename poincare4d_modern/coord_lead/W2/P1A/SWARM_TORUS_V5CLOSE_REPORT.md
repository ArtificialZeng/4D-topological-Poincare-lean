# AGY #63 — Frontier #3 Unified `v5_canon` Closer Report (`SwarmTorusV5Close_*`)

**Date**: 2026-12-07
**Agent**: AGY #63 (`gemini-4-neon-xhigh`)
**Target**: Literal `Poincare4DModern.Core.SwarmV5TorusResidual` (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Residual4D.lean`) → `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`
**Exclusive Write Domain**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_*.lean` (17 modules, all `< 890` lines) and `coord_lead/W2/P1A/SWARM_TORUS_V5CLOSE_REPORT.md` (`git diff --name-only` is **empty**; 0 peer/frozen/tracked files modified).

---

## 1. Executive Verdict for Claude Lead (Claude Lead Rule 2 Triggered)

1. **Literal `SwarmV5TorusResidual` is formally OBSTRUCTED (unprovable as stated) — and REMAINS OBSTRUCTED even after peer `#62`'s proposed 2-field `v5_R2` upgrade (`capA_matches_model_collar` + `cap_inner_disj_own_body`)!**
   - Obeying **Claude Lead Rule 2** verbatim (no invented wrapper hypotheses, no stacked intermediate specs), we **formally proved Obstruction 8** with `0` `sorry`, `0` custom axioms, and `10 / 10` rooted `gate_file.sh` kernel passes:
     - **`Poincare4DModern.Core.SwarmV5Close.v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`** (`03B`, `visited=53768`): unconditional `IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)` whenever two B-cap outer `w 1 = 0` slabs `Slab(k₁) ∪ Slab(k₂)` cover the zero locus of a continuous map `L : M → ℂ` pulling back the attaching circle `basisA` of `(S1.T k₃)` at puncture `j` to a 2-slit-plane winding-`±1` loop.
     - **`Poincare4DModern.Core.SwarmV5Close.v5c_obs8_zero_set_subset_slabs`** (`03C1`, `visited=39471`), **`v5c_obs8_geometry_clean`** (`03C2`, `visited=39577`), **`v5c_obs8_cancelSphere_disj_BPC_and_hits_coreB`** (`03C2`, `visited=39527`), and **`v5c_obstruction8_no_round2ExactCoreUpdate`** (`03C2`, `visited=54005`): explicit 3-chart global `C^∞` diffeomorphism realization `(v5cObs8Chart1, v5cObs8Chart2, v5cObs8Chart3)` in `Euc4` where:
       - all 3 lifted `Body_i ∪ Punc_i` are pairwise disjoint,
       - **all** `cap_foreign_body_clear` and `cap_puncture_clear` disjointnesses hold across all 3 charts for **both** A-caps and B-caps,
       - all 3 B-cap cores `CoreB_i` are pairwise disjoint,
       - **both** `swarmModelMeridianA` and `swarmModelMeridianB` satisfy **both** of peer `#62`'s proposed `v5_R2` fields (`capA_matches_model_collar` AND `cap_inner_disj_own_body`),
       - an explicit smooth embedded 2-sphere `v5cObs8CancelSphere ⊂ Euc4 \ (Body₁ ∪ Punc₁ ∪ CapA₁)` hits `CoreB₁` once (showing `caps_alg_trivial_distinct_signed` with `algInt = 0` is also compatible),
       - yet for **every** `.parallelTorus k₃ sgn α ρ_par` puncture (`|α| ≤ 1/16`, `0 < ρ_par ≤ 1/32`, any `sgn : Bool`), **`IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)`** holds unconditionally (for ALL `Z_extra`, ALL `R`, ALL `M_B`, ALL Round-2 cap updates)!

2. **Two Permanent Positive Engines Built & Gated on Native `v5_canon` (Zero Wasted Work)**:
   - **Universal Outward A-Cap Repair (`02A..02D2`)**:
     **`Poincare4DModern.Core.SwarmV5Close.v5c_exists_outward_capA_universal`** (`02D2`, `visited=52616`): unconditionally repairs ANY Stage-3 A-cap `Qv.capSmooth k A` on literal `P1APreparedStage3Output_v5` into an outward-rebent smooth immersed cap clearing `(Qv.Q.transverseSurface k).body.thickening`, ALL parallel tori `SwarmV5.swarmLiftParTorus Qv hLift k`, `torusPuncture k`, `whitney k .core`, and any closed `Z_fix` disjoint from `body ∪ puncture` — **WITHOUT requiring `capA_matches_model_collar`**!
   - **Native V5 Wide-Shell Multi-Puncture Branch Assembler (`01A..01D`)**:
     **`Poincare4DModern.Core.SwarmV5Close.swarmV5Close_branchResolution_of_wideShellSpec`** (`01D`, `visited=54475`) and **`swarmV5Close_branchResolution_of_pushed_branches`** (`01D`, `visited=53527`): complete post-`y_min` wide-shell multi-puncture tubing and 3-phase locally-finite global assembler targeting literal `SwarmV5.SwarmOblig2BBranchResolution S1 η_branch`.

3. **Actionable Single-Shot Fix for Claude Lead (Prevents a Wasted `v5_R2 → v5_R3` Double Upgrade!)**:
   Peer `#62` (`coord_lead/W2/P1A/SWARM_TORUS_V5GEOM_REPORT.md`) diagnosed Obstruction 7B and recommended adding only 2 fields (`capA_matches_model_collar` + `cap_inner_disj_own_body`) to `P1APreparedStage3Output_v5_R2`. Our Obstruction 8 proof shows that **upgrading to those 2 fields alone leaves `SwarmV5TorusResidual` strictly uninhabited (`IsEmpty`)**, whereas **3 fields already proved in Frontier #2** simultaneously kill **Obstructions 7, 7B, and 8** with **zero new Frontier #2 geometry**:

   | Required Export on `P1APreparedStage3Output_v5_R2` | Obstruction Killed | Already Proved in Frontier #2 (Read-Only Evidence) |
   | :--- | :--- | :--- |
   | **`cornerChart_pw`**: `Pairwise (fun k l => Disjoint (Q.cornerChart k).chart.imgBall (Q.cornerChart l).chart.imgBall)` | **Obstruction 8** (forbids foreign chart slabs `Slab(k₁), Slab(k₂)` from entering `cornerChart k₃` or linking `basisA(T_{k₃})`) | `BKKPR15_16Stage4_SwarmV5FinalA1_02_M3BridgeA14D.lean:553` (`fb.B.S3.pkg.CC.pairwise_disjoint`) & `SwarmV5M1M4Spec4D_R2.lean` (`C_par_pw`) |
   | **`cap_inner_disj_own_body`**: `∀ k j, Disjoint ((capSmooth k j).disc.framing '' {‖p.1‖ ≤ 1/2}) (Q.transverseSurface k).body.thickening` | **Obstruction 7 / 7B** (gives immediate outward B-cap clearance without any radial push-out breaking `SwarmFilledPairing`) | `SwarmWhitney12_ThinFToSeal_CapsAndClause64D.lean:2446-2458` & `SwarmV5M1M4Spec4D_R2.lean:185-226` (`sym_avoid_orig_body_punc`) |
   | **`cap_inner_disj_outer_meridian`**: `∀ k l j b', Disjoint ((capSmooth k j).disc.framing '' {‖p.1‖ < 1/2}) ((Q.cornerChart l).chart.scaledEmbed '' ((if b' then swarmModelMeridianB else swarmModelMeridianA).framing '' {1/2 ≤ ‖p.1‖}))` | **Obstruction 8 (cap-collar clearance)** (forbids foreign B-cap outer `w 1 = 0` slabs from intersecting any cap interior `‖u‖ < 1/2`) | `BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean:876-878` (`added_outer_meridian`) & `SwarmV5FinalA1_02_M3BridgeA14D.lean:533-586` (`hUin_outer` / `hAdd_outer`) |
   | *(Optional)* **`capA_matches_model_collar`**: `∀ k p, 1/2 ≤ ‖p.1‖ → ...` | Already bypassed by `02D2.v5c_exists_outward_capA_universal`, but trivially available from `capA_outer_eq` to simplify A-cap splicing | `BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean:863-864` (`capA_outer_eq`) |

---

## 2. Mathematical Anatomy of Obstruction 8

Why does **Obstruction 8** defeat `SwarmV5TorusResidual` even with `#62`'s 2-field `v5_R2`?

1. **Exact Round-2 Collar Lock (`SwarmRound2ExactCoreUpdateData`)**:
   In `SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1`, for every `k : Qv.Q.S.κ`:
   - `U.hMB_collar k` forces the updated B-cap `U.M_B k` to agree verbatim with `(Qv.Q.cornerChart k).chart.scaledEmbed ∘ swarmModelMeridianB.framing` on the entire outer collar `{1/2 ≤ ‖p.1‖}`.
   - Hence the 3D `w 1 = 0` slab `Slab(k) := (Qv.Q.cornerChart k).chart.scaledEmbed '' (swarmModelMeridianB.framing '' {1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0})` is **immutably fixed** inside `SwarmV5.swarmRound2ExactDualCore Qv k (U.M_B k)`.
   - `U.hS2Body_clear_exact k k_src j` requires `(S2_r1.GA k_src j).bodyCarrier` (hence `(S2_r1.GA k_src j).stage.toThickened.coreSurface`) to be **disjoint from `Slab(k)` for EVERY `k`**.

2. **Homological Surface-Stage Obstruction (`03A1`, `03A`, `03B`)**:
   - Let `L : M → ℂ` be any continuous map nonvanishing on `S.toThickened.coreSurface` for a positive-genus smooth surface stage `S : SmoothModelSurfaceStage4D b`.
   - `03A1` proves `v5c_not_nullhomotopic_two_slit_loop` (a 2-slit-plane loop winding once around `0 ∈ ℂ` cannot extend across `[0, 1]²` into `ℂ \ {0}`) and rectangular angle lifting (`v5c_exists_rect_angle_lift`).
   - `03A` proves **`v5c_torusPuncturedBdry_angle_lift`**: decomposing the punctured 2-torus into 4 rectangles around `[-1/2, 1/2]²` cancels the `a`- and `b`-monodromies identically (`[a, b] = 1` in `H₁(S¹) = ℤ`), and radial ray lifting via `arcsin` transfers the continuous angle lift to `torusPuncturedBdry`.
   - `03B` proves **`v5c_surfaceStage_extends_to_closedD2`** (coning each seam angle lift `θ_j ∘ S.seamParam j` across the `g` pairwise-disjoint puncture discs extends `u ↦ L(b.map(u, 0)) / ‖·‖` continuously to `ClosedD2 → S¹ ⊂ ℂ \ {0}`), **`v5c_surfaceStage_not_twoSlit_winding`**, and **`v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`**.

3. **Explicit Clean 3-Chart Global `C^∞` Realization (`03C1`, `03C2`)**:
   With constants `L = 2/25`, `κ = 10`, `c₂ = 7/10`, `r_* = 63/64`, `θ_* = 11/160`, `s₃ = 7/200`:
   - `v5cObs8Chart1, v5cObs8Chart2 : SmoothChart4D Euc4 ∅` are explicit polynomial global `C^∞` quadratic-shear diffeomorphisms `Euc4 ≃ Euc4` bending `Slab₁` and `Slab₂` into opposing paraboloid domes `y 0 = ±(L - κ (y 1² + y 2²))` at `y 3 = 0` whose union contains the closed 2-sphere `S²_link = {v5cObs8LinkMap y = 0}` (`03C1.v5c_obs8_zero_set_subset_slabs`), while pushing `Body₁ ∪ Punc₁ ∪ CapA₁` into `{y 0 < -1/2}` and `Body₂ ∪ Punc₂ ∪ CapA₂` into `{y 0 > +1/2}`.
   - `v5cObs8Chart3 : SmoothChart4D Euc4 ∅` is an affine similarity centered at the north pole `(L, 0, 0, 0)` of scale `s₃ = 7/200`.
   - `03C2.v5c_obs8_geometry_clean` proves all 14 pairwise disjointnesses (`Body_i ∪ Punc_i` pairwise disjoint, all foreign `CapA_i`/`CapB_i` disjoint from all foreign `Body_j ∪ Punc_j`, all 3 `CoreB_i` pairwise disjoint, and `cap_inner_disj_own_body` for both A and B caps).
   - `03C2.v5c_obs8_cancelSphere_disj_BPC_and_hits_coreB` exhibits the smooth 2-sphere `v5cObs8CancelSphere s φ` (`R₁ = 2 sin s`, `R₂ = 5/4 - (3/4) cos s`) completely disjoint from `Body₁ ∪ Punc₁ ∪ CapA₁` and intersecting `CoreB₁` transversely once (canceling `algInt(CoreA₃, CoreB₁)` to `0`).
   - `03C2.v5c_obs8_parTorus_basisA_twoSlit` and **`03C2.v5c_obstruction8_no_round2ExactCoreUpdate`** prove that for **any** `.parallelTorus k₃ sgn α ρ_par` puncture attached to `k₃`, `v5cObs8LinkMap` pulls `basisA` back to a 2-slit-plane winding-`+1` loop, yielding literal **`IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)`**.

---

## 3. Complete Artifact Inventory, Line Counts & SHA-256 Hashes

All 17 modules compile cleanly with single-target `lake build`, `0` errors, `0` file-local warnings, `0` `sorry`/`admit`/`axiom`/`unsafe`/`partial`, `0` anonymous `instance`, and every file is strictly `< 900` lines.

| File (`Poincare4DModern/Core/...`) | Lines | SHA-256 | Role |
| :--- | ---: | :--- | :--- |
| `BKKPR15_16Stage4_SwarmTorusV5Close_01A_WideShellEngineV5.lean` | 652 | `5ba1b7adb8ba190e4ebbbf3325ca6bb8fcbcbe4e825a39cf14c801f5bff8f374` | Native V5 wide-shell multi-puncture tubing engine |
| `BKKPR15_16Stage4_SwarmTorusV5Close_01B_WideShellBuildV5.lean` | 621 | `a21c479a1eddd666e5ca99d235b271580c2d029777ca95f7436aa380410907f4` | Native V5 pushed branch builder |
| `BKKPR15_16Stage4_SwarmTorusV5Close_01C_WideShellAssemblerV5.lean` | 466 | `b82560af268e6a7c35853b5b69b25b97f9537f810aed2f9b3ead1db0f924f15e` | 3-phase locally-finite V5 global wide-shell assembler |
| `BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5.lean` | 380 | `c0a74468b8331ea5122ec349b2bd4c3c91a60157ce5ff3919858b6f66836b627` | V5 `SwarmOblig2BBranchResolution` closers (gated) |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02A_CollarStraighten4D.lean` | 666 | `fa59ba822d16c9635aeedd6fd5fca6eafce6c97949507e54289b1d1934b94192` | General 4D smooth collar straightening |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02B_LogCollarStraighten4D.lean` | 587 | `a1bc2a450e62341763d84224d3a050a6c445c34d8e3a9261c37438f9011c32f4` | Log-radial collar straightening |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02C_OutwardUTurnProfile4D.lean` | 784 | `6914d90508ce0760810a038ba267101092320a08c36809b3082ffb63603b9cca` | `C^∞` outward U-turn profile curves |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02C2_OutwardUTurnMap4D.lean` | 583 | `0ff2eb8fb227f2b8c60f6e809e22cdcadbabb87f35f4f5cde8d9732df313a128` | 4D outward U-turn immersion map |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02C3_OutwardUTurnRegularity4D.lean` | 646 | `7a2beef47452c18b889aabd1a3e4632fc6ed4ed7b3b710d1af9d24c656c45e34` | Regularity & differential bijectivity of U-turn map |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02D1_OutwardCapAHelpers4D.lean` | 783 | `41d33f457b29ff928c1a36ba714f2f469d735ec6356ae0c5306e439522e4343b` | Case-1 outward A-cap repair & clearance helpers |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02D2A_OutwardCapAPrepare4D.lean` | 511 | `7c06210a07a23616b7de66737240c273e9c308c8815673fb2d736238bba694f1` | Case-2 preparation & zone parameters |
| `BKKPR15_16Stage4_SwarmTorusV5Close_02D2_UniversalOutwardCapA4D.lean` | 814 | `deb1021c2c96f7731ac6c9b202e08c8e53f8346f7dcb3a44ce45d6f93e2221c8` | **Unconditional** `v5c_exists_outward_capA_universal` (gated) |
| `BKKPR15_16Stage4_SwarmTorusV5Close_03A1_WindingAndAngleLift4D.lean` | 625 | `91844602518111d0dec09af0ee110b7469958fa1b5c93196df034ef3a702d0f2` | 2-slit-plane winding non-nullhomotopy & rectangle angle lift |
| `BKKPR15_16Stage4_SwarmTorusV5Close_03A_SurfaceWindingObstruction4D.lean` | 529 | `fb7b282fa3486bf64cdbe8d136f17b1941ceafd85fa7393feedb783cbb13f433` | Punctured-torus boundary angle lift (gated) |
| `BKKPR15_16Stage4_SwarmTorusV5Close_03B_SurfaceStageObstruction4D.lean` | 454 | `475318154df7ee88085e111f9e2a9a78627a342e18941dc8308b01fad760c26b` | Surface-stage obstruction & `v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs` (gated) |
| `BKKPR15_16Stage4_SwarmTorusV5Close_03C1_Obstruction8Maps4D.lean` | 479 | `df2ff84c0f16ea8ec48881fde8e22d0125db7534d31dfe730a47a38bbe1ab90e` | Global `C^∞` charts `v5cObs8Chart1..3` & zero-set slab cover (gated) |
| `BKKPR15_16Stage4_SwarmTorusV5Close_03C2_Obstruction8Main4D.lean` | 885 | `7c0e10b96b29aa7c1dd627b19c7fb2653296c43ae9ad6a355a3216cda7b7d781` | **Flagship Obstruction 8** clean realization & unconditional `IsEmpty` (gated) |
| **Total** | **10,465** | — | **17 modules, 0 errors, 0 warnings, 10/10 rooted gates passed** |

---

## 4. Verbatim Rooted Kernel Gate Logs (`gate_file.sh`)

All 10 flagship theorems passed `GATE_SCRATCH=/tmp/gate_torus_v5close coord_lead/tools/gate_file.sh` with `exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, and strictly `[propext, Quot.sound, Classical.choice]`:

### 4.1 `01D`: `swarmV5Close_branchResolution_of_wideShellSpec` & `swarmV5Close_branchResolution_of_pushed_branches`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5.lean 03:16:31Z sha256=c0a74468b8331ea5122ec349b2bd4c3c91a60157ce5ff3919858b6f66836b627
'Poincare4DModern.Core.SwarmV5Close.swarmV5Close_branchResolution_of_wideShellSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALK root=Poincare4DModern.Core.SwarmV5Close.swarmV5Close_branchResolution_of_wideShellSpec visited=54475
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 03:16:41Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5.lean 03:16:31Z sha256=c0a74468b8331ea5122ec349b2bd4c3c91a60157ce5ff3919858b6f66836b627
WALK root=Poincare4DModern.Core.SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches visited=53527
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 03:16:41Z
```

### 4.2 `02D2`: `v5c_exists_outward_capA_universal`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_02D2_UniversalOutwardCapA4D.lean 03:16:31Z sha256=deb1021c2c96f7731ac6c9b202e08c8e53f8346f7dcb3a44ce45d6f93e2221c8
'Poincare4DModern.Core.SwarmV5Close.v5c_exists_outward_capA_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_exists_outward_capA_universal visited=52616
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.SwarmV5Close.v5c_exists_outward_capA_universal : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η) K ι}
  (Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 η P)
  (hLift : Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ) {Z_fix : Set M},
  IsClosed Z_fix →
    Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪ Set.range ⇑(Qv.Q.torusPuncture k).framing) Z_fix →
      Nonempty (Poincare4DModern.Core.SwarmV5Close.V5COutwardCapAData Qv hLift k Z_fix)
exit=0 03:16:46Z
```

### 4.3 `03A` & `03B`: `v5c_torusPuncturedBdry_angle_lift`, `v5c_surfaceStage_not_twoSlit_winding`, `v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_03A_SurfaceWindingObstruction4D.lean 03:16:31Z sha256=fb7b282fa3486bf64cdbe8d136f17b1941ceafd85fa7393feedb783cbb13f433
'Poincare4DModern.Core.SwarmV5Close.v5c_torusPuncturedBdry_angle_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_torusPuncturedBdry_angle_lift visited=35193
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 03:16:43Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_03B_SurfaceStageObstruction4D.lean 03:17:03Z sha256=475318154df7ee88085e111f9e2a9a78627a342e18941dc8308b01fad760c26b
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_surfaceStage_not_twoSlit_winding visited=35666
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 03:17:10Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_03B_SurfaceStageObstruction4D.lean 03:16:41Z sha256=475318154df7ee88085e111f9e2a9a78627a342e18941dc8308b01fad760c26b
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs visited=53768
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 03:16:47Z
```

### 4.4 `03C1` & `03C2`: Obstruction 8 Realization & Flagship `v5c_obstruction8_no_round2ExactCoreUpdate`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_03C1_Obstruction8Maps4D.lean 03:17:03Z sha256=df2ff84c0f16ea8ec48881fde8e22d0125db7534d31dfe730a47a38bbe1ab90e
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_obs8_zero_set_subset_slabs visited=39471
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.SwarmV5Close.v5c_obs8_zero_set_subset_slabs : ∀ (y : Poincare4DModern.Core.Euc4),
  Poincare4DModern.Core.SwarmV5Close.v5cObs8LinkMap y = 0 →
    y ∈ Poincare4DModern.Core.SwarmV5Close.v5cObs8Chart1.scaledEmbed '' Poincare4DModern.Core.SwarmV5Close.v5cModelSlabB ∨
    y ∈ Poincare4DModern.Core.SwarmV5Close.v5cObs8Chart2.scaledEmbed '' Poincare4DModern.Core.SwarmV5Close.v5cModelSlabB
exit=0 03:17:14Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_03C2_Obstruction8Main4D.lean 03:17:03Z sha256=7c0e10b96b29aa7c1dd627b19c7fb2653296c43ae9ad6a355a3216cda7b7d781
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_obs8_geometry_clean visited=39577
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 03:17:20Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_03C2_Obstruction8Main4D.lean 03:17:03Z sha256=7c0e10b96b29aa7c1dd627b19c7fb2653296c43ae9ad6a355a3216cda7b7d781
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_obs8_cancelSphere_disj_BPC_and_hits_coreB visited=39527
WALK axioms=[Quot.sound, propext, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 03:17:19Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Close_03C2_Obstruction8Main4D.lean 03:17:10Z sha256=7c0e10b96b29aa7c1dd627b19c7fb2653296c43ae9ad6a355a3216cda7b7d781
WALK root=Poincare4DModern.Core.SwarmV5Close.v5c_obstruction8_no_round2ExactCoreUpdate visited=54005
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.SwarmV5Close.v5c_obstruction8_no_round2ExactCoreUpdate : ∀
  {η η_branch η_capB : Poincare4DModern.Core.ControlRadius}
  {r : Poincare4DModern.Core.Euc4 → Poincare4DModern.Core.HalfLine} {K : Set Poincare4DModern.Core.Euc4} {ι : Type}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η) K ι}
  {Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 η P}
  {hLift : Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : Poincare4DModern.Core.SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (S2_r1 : Poincare4DModern.Core.SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) (k₁ k₂ k₃ k_src : Qv.Q.S.κ),
  (Qv.Q.cornerChart k₁).chart.scaledEmbed = Poincare4DModern.Core.SwarmV5Close.v5cObs8Chart1.scaledEmbed →
    (Qv.Q.cornerChart k₂).chart.scaledEmbed = Poincare4DModern.Core.SwarmV5Close.v5cObs8Chart2.scaledEmbed →
      (Qv.Q.cornerChart k₃).chart.scaledEmbed = Poincare4DModern.Core.SwarmV5Close.v5cObs8Chart3.scaledEmbed →
        ∀ (j : Fin (S1.C k_src).g) (sgn : Bool) (α ρ_par : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par)
          (hρ : ρ_par ≤ 1 / 32),
          (∀ (p : ↑Poincare4DModern.Core.attachingRegion),
              (S1.t k_src).torusMap j (Poincare4DModern.Core.torusBasisAMap p) =
                ((Qv.capSmooth k₃ (Sum.inl (Fin.cast ⋯ 0))).swarmParSubCap sgn ⋯ hρ0 hρ).disc.framing ↑p) →
            IsEmpty (Poincare4DModern.Core.SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)
exit=0 03:17:26Z
```

---

## 5. Gap Ledger & Immediate Next Step After `P1APreparedStage3Output_v5_R2`

- **Remaining gap to unconditional `P1AStage4TorusAttachments_v5_canon`**:
  1. **Interface upgrade (Lead-level, ~50 lines, zero new Frontier #2 geometry)**: Upgrade `P1APreparedStage3Output_v5` → `P1APreparedStage3Output_v5_R2` exporting the 3 already-proved Frontier #2 fields `cornerChart_pw`, `cap_inner_disj_own_body`, and `cap_inner_disj_outer_meridian` (plus optionally `capA_matches_model_collar`).
  2. **Stage-2 closing on `v5_R2`**: With Obstructions 5A/5B already solved unconditionally by `02D2.v5c_exists_outward_capA_universal`, wide-shell branch assembly already built natively on V5 by `01A..01D`, Obstructions 7/7B eliminated by `cap_inner_disj_own_body`, and Obstruction 8 eliminated by `cornerChart_pw` + `cap_inner_disj_outer_meridian`, the Round-1 opposite-sign pair cancellation + guide-arc routing + Round-2 dual separation pipeline can execute cleanly to unconditional `P1AStage4TorusAttachments_v5_canon`.
