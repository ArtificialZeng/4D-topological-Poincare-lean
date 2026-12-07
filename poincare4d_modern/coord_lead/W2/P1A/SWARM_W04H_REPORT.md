# Frontier #2 `04H` Report — Unconditional `SwarmW09Stage3Package`

**Date**: 2026-12-07  
**Owner**: AGY #16  
**Status**: **COMPLETE — COMPILED (0 ERRORS, 0 WARNINGS), HYGIENE-CLEAN (0 `sorry`/`admit`/`axiom`/`instance`), AND ROOT-GATED (3/3 ROOTS)**

---

## 1. Executive Summary

The three-module `04H` stack (8,252 lines total; 34 MB combined `.olean`s) **unconditionally** constructs `SwarmW09Stage3Package η_fill P` for every control radius `η_fill`, two-scale smooth DET input `P`, and piece-scale Casson geometric datum `A`, preserving both disc cores `(S3.S.F' i).core = (A.F i).core` and dual sphere cores `(S3.S.G' i).core = (A.G i).core` verbatim:

1. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H1_PolarReframe4D.lean`** (3,198 lines; 12 MB `.olean`, reused hot without rebuild)
   - Exports **`Poincare4DModern.Core.swarmW04H1_exists_reframedData`** and **`Poincare4DModern.Core.swarmW04H1BuildStage3`**.
   - Performs 2-step core-preserving polar sheet reframing (`A_polar`) + Voronoi-guarded radial normal thinning (`A'`) on any `Close2CollarCornerFamily A`, simultaneously discharging `Nonempty S.Stage3FramingPushoutTubes` and `S.OuterCollarMatchesTwistedModel`.
2. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D.lean`** (2,880 lines; 11 MB `.olean`)
   - Exports **`Poincare4DModern.Core.SwarmW04H2CleanCrossFamily`**, **`Poincare4DModern.Core.swarmW04H2_exists_cleanCrossFamily`**, **`swarmW04H2_exists_perPair_cleanLens`**, **`swarmW04H2_coreParam_surj_away_from_bdry`**, **`swarmW04H2_thin_disc_interior`**, and **`swarmW04H2_splice_disc_into_lens`**.
   - Upgrades `04G`'s `SwarmW04GWholeFamily A` via per-pair clean tubing, interior normal thinning, `09B1`'s `swarmW09B_exists_crossGeneric_v4_discFamily`, and open-cover lens splicing to produce globally `C^∞`, regular, locally finite, piece-scale lens maps `C.Ψ k` agreeing verbatim with `(C.F.W k).Ψ_W` near `parabLensBdry4D`, completely disjoint from `stage3WhitneyObstacle P A.F` on `parabLensInt2D`, and satisfying full family-wide `CrossGeneric_v4` (`cross_transverse`, `cross_finite_dp`, `cross_no_triple`).
3. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_Stage3Package4D.lean`** (2,174 lines; 11 MB `.olean`)
   - Exports **`Poincare4DModern.Core.swarmW04H_exists_stage3Package`** — **100% UNCONDITIONAL** producer:
     ```lean
     theorem swarmW04H_exists_stage3Package
         (η_fill : ControlRadius)
         (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
         (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
         ∃ S3 : SwarmW09Stage3Package η_fill P,
           (∀ i : ι, (S3.S.F' i).core = (A.F i).core) ∧
           (∀ i : ι, (S3.S.G' i).core = (A.G i).core)
     ```

All 29 frozen files, `04E*`/`04F*`/`04G*`/`05*`/`06*`/`07*`/`08*`/`09*`/`Close*`/`SwarmTorus*`, sibling `04H_ThinF*`/`04H_BandTube*` files, and `sources/` were kept **100% untouched**. `04H1.olean` was kept untouched hot (`Dec 6 23:10`).

---

## 2. Field-by-Field Discharge of `SwarmW09Stage3Package`

| `SwarmW09Stage3Package` Field(s) | Exact Producer in `04H` Stack | Key Mechanism |
| :--- | :--- | :--- |
| `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` | `swarmW04H1BuildStage3` (`04H1:2200`) | Zero-transport core-preserving assembly from `fam`, `ref : SwarmW04H1ReframedData fam`, and band-thinned `Wd`. |
| `pushTubes`, `charts` | `ref.pushout_and_charts` via `swarmW04H1_exists_reframedData` (`04H1:2641`) | 2-step polar reframing + radial thinning (`boostRadialThinProfile`). |
| `excision` | `swarmW04HCastExcision` + `close2_relativeCollarExcision` (`Close2_01D`) | Built on `U k = (item k).collarExt '' boostAnnulusOpen (1/8)` and cast across `stage3WhitneyObstacle P A.F = stage3WhitneyObstacle P S.F'` (`ref.core_eq`). |
| `collarDomain`, `collarExt`, `collarDomain_open`, `collarDomain_contains`, `collarExt_smooth`, `collarExt_regular`, `collarExt_eq` | `close2CollarDomain` and `(Setup.item k).collarExt` (`Close2_02`'s `exists_close2CollarCornerItem`) | Direct `Close2CollarCornerItem` fields on shrunk collar radii `ρ' k`. |
| `bandStart`, `bandStart_pos`, `bandStart_lt_half` | `fun _ => 7 / 16` | Constant `0 < 7/16 < 1/2`. |
| `inner_match` | `hWd_band` + `swarmW04G_handleMap_eq_lin` | For `p : outerCollarAnnulus` with `‖p.1.1‖ ≤ 1/2`, `preparedInnerHandle p hp = (2 • p.1.1, p.1.2)` satisfies `‖2 • p.1.1‖ ≥ 1/2 ≥ 7/16`, where `Wd` matches `(item k).collarExt ((1/2) • ·, ·)` verbatim. |
| `central_core_clear`, `band_regular_injective`, `whitney_dp_open` | `hCore_eq_collar` via `Setup.hOwn_pullback` + `swarmW04H_close2CollarEmbed_eq_lensLift` | Own deep-core margin `δ_own k` forces any coincidence between `C.Ψ k ∘ swarmW04LensLift` and `F.Φ_col k` near `parabLensBdry4D` into the injective twist collar; normal vanishing gives `v = 0` and `(1/2) • x = u`. |
| `foreign_core_clear` | `Setup.hFor_disj` | Compactness + `C.lf` isolate `F.Φ_col l '' thickening (δ_for l) parabLensBdry4D` from every foreign lens core `C.Ψ k (swarmW04LensLift '' parabLens2D)` (`k ≠ l`). |
| `band_own_clear`, `band_foreign_clear` | `(item k).collarExt_injOn` and `F.N_pw` | Band maps into `collarExt k` with `‖(1/2) • p.1‖ < 1/2` (for `‖p.1‖ < 1`), inside pairwise-disjoint `interior (F.N k)`. |
| `whitney_transverse`, `whitney_no_triple` | `C.cross_transverse`, `C.cross_no_triple` (`04H2`) + `swarmW04H2_tr_transport` | Pulled back along the global `C^∞` diffeomorphic-fderiv injection `swarmW04GCoreParam (item k).r_e`. |
| `cornerSide`, `pkg : SwarmW07CliffordPackage S cornerSide` | `fun _ => true`, `CC : SwarmW07CleanCornerChart`, `swarmW07CliffordData`, `CC.cliffordModel`, `swarmW04H_body_transverse_of_tubNhdNormalForm`, `swarmW07_meridianA_unique_sheet_hit`, `swarmW07_meridianB_unique_sheet_hit` | Exact quarter-plane normal form established on the open tubular neighborhood `DiffTop.cliffordTubularNhd 1` (avoiding the corner double point `0`, which sits outside `r_e`-cut `Wd.core`), using `swarmW04H2_coreParam_surj_away_from_bdry` and `close2CornerEmbedUnit_tubNhd_disjoint_thickening`. |
| `private_hit_room` | `pkg.q_core k` + `Setup.hOwn_pullback` + `swarmW04H2_coreParam_zero` + `close2Psi2_mem_thickening` | Shows the unique preimage `x` of `q k` satisfies `0 < ‖x.1‖` (since `coreParam r_e 0 = 0` while `|w_q 1| ≥ 1/2`) and `‖x.1‖ < 7/16 = bandStart k` (since `7/16 ≤ ‖x.1‖` would put `w_q ∈ thickening r_e parabLensBdry4D`). |

---

## 3. Architecture of `BKKPR15_16Stage4_SwarmWhitney04H_Stage3Package4D.lean`

| Section | Lines | Key Declarations | Mathematical Role |
| :--- | :--- | :--- | :--- |
| **Section 1: Helpers** | 50–675 | `swarmW04H_lensInnerMap_ball_mono`, `swarmW04HShrinkWhitneyOnCollar`, `swarmW04HCastExcision`, `swarmW04HCastSmoothTransverseChart`, `swarmW04H_close2CollarEmbed_eq_lensLift`, `swarmW04H_body_transverse_of_tubNhdNormalForm` | Proves shrinking `ε` monotonically expands `lensInnerMap ε '' ball 0 (1 - ε²/8)` (allowing `FramedWhitneyDiscOnCollar4D` collar radius shrinking while fixing `m`, `lam_box`, `Ψ_W` definitionally); inverts `close2CollarEmbed r_e x = swarmW04LensLift p` without `‖u‖ ≤ 1/2`; proves Clifford body transversality directly from `cliffordTubularNhd 1` normal form. |
| **Section 2: Shrunk Collar-Corner Setup** | 677–1060 | `SwarmW04HCollarCornerSetup`, `swarmW04H_exists_margins`, `swarmW04H_exists_collarCornerSetup` | Extracts per-pair `(ρ_inj, δ_own, δ_for, ρ_tw_safe)` and shrunk `ρ' k ≤ min (ρ_tw_safe k) (min (δ_own k) (min (δ_for k) (min (C.r_top k) (min (F.c k) (F.ρ_cl k)))))`, invoking `Close2_02`'s `exists_close2CollarCornerItem` on `W' k` with `r₀ k = ρ' k / 8`. |
| **Section 3: Master Assembly** | 1062–2174 | `swarmW04H_exists_stage3Package` | Restricts `C.Ψ k` to `D_pre`, applies `swarmW04H2_thin_disc_interior` at `R = 7/16` against `stage3WhitneyObstacle P A.F` to get `Wd`, packages `fam : Close2CollarCornerFamily A` with `close2_relativeCollarExcision`, calls `swarmW04H1_exists_reframedData fam`, constructs `CC` and `pkg`, and discharges every `SwarmW09Stage3Package` field plus core preservation. |

### Key Compilation Fixes Completed in `04H2` (Resume)
- Replaced implicit `Metric.thickening_mono ... _` wildcard inside `ContMDiffOn.comp` in `swarmW04H2_exists_r_avoid` with explicit `Set.MapsTo` + `parabLensBdry4D` (eliminating `topTwistDiffeo` `whnf` unfolding).
- Added explicit `(α := ...) (β := ...)` arguments to `manifoldTransverseSign4D_ne_zero_iff_transverse` and fixed `manifoldTransverseSign4D_swap` rewrite orientation in `swarmW04H2_exists_cleanCrossFamily` (reducing full `04H2` compile time from timeout to 15.7s).
- Switched `Metric.cthickening_subset_thickening` (`NNReal`) to `Metric.cthickening_subset_thickening'` (`ℝ`), fixed 4 trivial `rfl`/`unfold`/argument mismatches, and removed the unused `<;> norm_num` warning at line 2519.

---

## 4. File Hashes, Sizes, Build & Hygiene Verification

### File Stats & SHA-256 Hashes

| Artifact | Lines | Size | SHA-256 |
| :--- | :---: | :---: | :--- |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H1_PolarReframe4D.lean` | `3198` | `198K` | `a34c8ee82232ccd681ea03663e51b6e192fa5cad704fc5c9da4552e35c87dc3f` |
| `.lake/build/lib/lean/.../BKKPR15_16Stage4_SwarmWhitney04H1_PolarReframe4D.olean` | — | `12M` | `90878bb534fef2a99fc634f924d91b9ac52df78d716db1e55f892b6c53af48ed` |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D.lean` | `2880` | `178K` | `a8069d3cd4b15932770f8f019c8ef150db93ca388c00268adba74e87bc6ed2fa` |
| `.lake/build/lib/lean/.../BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D.olean` | — | `11M` | `ad1f297dbf8d546dcceac0a77b738464cc18f60c6ae0883fdb32495ea4588426` |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_Stage3Package4D.lean` | `2174` | `135K` | `8b181cfe8cdfa748e61b114e13adc2d30cd335450993b906d8e5d05c7cdb9428` |
| `.lake/build/lib/lean/.../BKKPR15_16Stage4_SwarmWhitney04H_Stage3Package4D.olean` | — | `11M` | `792728cae64f308f86569c1e3c29ebde4373f6d8d3c65bcceb23e5d4b86d44c7` |

### Single-Target Build Command & Result
```bash
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_Stage3Package4D
```
- **Exit code**: `0` (`Build completed successfully (3857 jobs)`, 30s build for `04H_Stage3Package4D`; `04H1` and `04H2` replayed)
- **File-local errors**: `0` across all 3 files
- **File-local warnings**: `0` across all 3 files
- **Hygiene regex `\b(sorry|admit|axiom|instance)\b`**: `0` matches across all 3 files (`HYGIENE_CLEAN: 0 matches`)

### `#print axioms` Output (All 8 Audited Exports Across `04H1` / `04H2` / `04H`)
```text
'Poincare4DModern.Core.swarmW04H1BuildStage3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H1_exists_reframedData' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_coreParam_surj_away_from_bdry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_thin_disc_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_splice_disc_into_lens' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_exists_perPair_cleanLens' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_exists_cleanCrossFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_exists_stage3Package' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Rooted Gate Outputs (`coord_lead/tools/gate_file.sh`, 3/3 PASSED)

### Gate 1: `Poincare4DModern.Core.swarmW04H_exists_stage3Package`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_Stage3Package4D.lean 16:46:09Z sha256=8b181cfe8cdfa748e61b114e13adc2d30cd335450993b906d8e5d05c7cdb9428
'Poincare4DModern.Core.swarmW04H_exists_stage3Package' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmW04H_exists_stage3Package visited=57652
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmW04H_exists_stage3Package : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} (η_fill : Poincare4DModern.Core.ControlRadius)
  (P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι)
  (A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))),
  ∃ S3, (∀ (i : ι), (S3.S.F' i).core = (A.F i).core) ∧ ∀ (i : ι), (S3.S.G' i).core = (A.G i).core
exit=0 16:46:54Z
```

### Gate 2: `Poincare4DModern.Core.swarmW04H2_exists_cleanCrossFamily`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D.lean 16:46:09Z sha256=a8069d3cd4b15932770f8f019c8ef150db93ca388c00268adba74e87bc6ed2fa
'Poincare4DModern.Core.swarmW04H2_coreParam_surj_away_from_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmW04H2_thin_disc_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_splice_disc_into_lens' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_exists_perPair_cleanLens' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H2_exists_cleanCrossFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmW04H2_exists_cleanCrossFamily visited=54728
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmW04H2_exists_cleanCrossFamily : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η_fill : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι}
  (A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))),
  Nonempty (Poincare4DModern.Core.SwarmW04H2CleanCrossFamily A)
exit=0 16:46:35Z
```

### Gate 3: `Poincare4DModern.Core.swarmW04H1_exists_reframedData`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H1_PolarReframe4D.lean 16:47:08Z sha256=a34c8ee82232ccd681ea03663e51b6e192fa5cad704fc5c9da4552e35c87dc3f
'Poincare4DModern.Core.swarmW04H1BuildStage3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H1_exists_reframedData' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmW04H1_exists_reframedData visited=51840
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmW04H1_exists_reframedData : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η_fill : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι}
  {A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))}
  (fam : Poincare4DModern.Core.Close2CollarCornerFamily A), Nonempty (Poincare4DModern.Core.SwarmW04H1ReframedData fam)
exit=0 16:48:56Z
```
