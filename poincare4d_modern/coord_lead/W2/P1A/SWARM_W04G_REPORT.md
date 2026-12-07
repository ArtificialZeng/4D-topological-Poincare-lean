# Frontier #2 `04G` Report — Unconditional `SwarmW04FCollarData` & `Stage3CleanDualOutput`

**Date**: 2026-12-06  
**Owner**: AGY #14  
**Status**: **COMPLETE — COMPILED, HYGIENE-CLEAN, AND ROOT-GATED (3/3 ROOTS)**

---

## 1. Executive Summary

`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D.lean` (1,744 lines; 7.7 MB `.olean`) unconditionally constructs `SwarmW04FCollarData` and discharges:

1. **`Poincare4DModern.Core.swarmW04G_exists_collarData`** — produces `F : SwarmW04EGPFamily A`, `b_W`, `Wd`, all five Whitney disc properties (`small`, `lf`, `bij`, `dp_open`, `dp_fin`), and `Nonempty (SwarmW04FCollarData F b_W)`.
2. **`Poincare4DModern.Core.swarmW04G_exists_stage3CleanDualOutput`** — **UNCONDITIONAL** producer of `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` preserving the exact cores `(S.F' i).core = (A.F i).core` and `(S.G' i).core = (A.G i).core`, obtained by plugging `swarmW04G_exists_collarData` directly into Module 04F's `swarmW04F_stage3_of_exists_collar`.
3. **`Poincare4DModern.Core.swarmW04G_whitneyDiscObligation`** — unconditional inhabitant of `SwarmW02WhitneyDiscObligation`.

All 29 frozen files, all hot `04E1..04F` / `04B..04D` / `05*` / `06*` / `07*` / `08*` / `09*` / `Close2*` `.olean`s, and `sources/` were kept **100% untouched**. Furthermore, `04G` imports `BKKPR15_16_Close2_01B_Psi2AndCollarEmbed4D` directly (decoupled from `Close2_02`), keeping the import cone minimal and immune to parallel edits on `Close2_02`.

---

## 2. Architecture of `BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D.lean`

| Section | Lines | Key Declarations | Mathematical Role |
| :--- | :--- | :--- | :--- |
| **Section 1: Euclidean Handle & Core Reparametrisation** | 65–408 | `swarmW04G_topTwistDiffeo_mem_sheets_iff`, `swarmW04G_close2CollarEmbed_bidisc_mem_thickening`, `swarmW04GHandleMap`, `swarmW04GCoreParam`, `swarmW04G_exists_dp_margin` | Proves `close2CollarEmbed r_e` maps `close2BidiscDomain = {‖u‖ < 5/4, ‖v‖ < 5/4}` into `Metric.thickening r_e parabLens4D`; builds the globally `C^∞` handle map `swarmW04GHandleMap r_e` (agreeing with `close2CollarEmbed r_e ((1/2) • u, v)` on `{‖u‖ < 17/16, ‖v‖ < 17/16}` with bijective `fderiv`) and globally injective `C^∞` core parameter `swarmW04GCoreParam r_e u = close2Psi2 r_e (close2RadU ((1/2) • u))`; extracts a positive boundary double-point margin `δ_dp > 0` for `W.wCore`. |
| **Section 2: Whole-Interior Generic A4 Whitney Family** | 410–1112 | `SwarmW04GWholeFamily`, `swarmW04G_outer_twist_slot`, `swarmW04G_exists_wholeFamily` | Shrinks A4's oriented collar chart `Φ_col` via `swarmW04B_exists_cleanCollar` + `swarmW06C_mem_modelObstacle_iff_sheets`, invokes `exists_framed_whitney_disc_on_collar_band_margin_4d` with closed transition-band obstacle `Q_fg = (⋃ F'.core) ∪ (⋃ G'.core)` and finite surface/double-point probes; resolves the outer collar region via `collarTwistMap_core_meet_sheets`, `collarTwistMap_core_transverse_parabSheetG`, `stage3_model_transverse_transport`, `stage3_transverse_transfer_right`, and `swarmW04B_window_partner` (transverse `|m|` boundary-twist hits on `secondDisc`, zero `F'` preimage collisions, zero `G'` hits). |
| **Section 3: Matched Smooth Outer Collar & Tubed Whitney Disc** | 1114–1668 | `SwarmW04GWholeFamily.exists_pair_collar_and_whitney` | Chooses `r_e = min (δ_dp/2) (min (ρ'_top/2) (min (W.r_top/2) (1/4)))`; constructs `collarExt z = Φ_col (topTwistDiffeo W.m (close2CollarEmbed r_e z))`, `b_W`, `b_W_K`, and `outerCollar : OuterWhitneyCollar4D b_W b_W_K` inside `interior (F.N k)` containing both paired double points (`pair_in_collar` via `close2CollarEmbed_doublePoints`); constructs the matched inner disc `D₀` (`extMap = W.Ψ_W ∘ swarmW04GHandleMap r_e`) discharging all 11 fields of `SwarmW04EDiscGP0 A D₀`; runs `04E8` (`swarmW04E_exists_dpAvoid`) + `04E5` (`swarmW04E_whitney_of_discGP`) + `04E9` (`swarmW04E_small_of_range`) to tube all `F'` hits into `G'` push-offs while keeping `b_W` fixed verbatim. |
| **Section 4: Global Assembly** | 1670–1744 | `swarmW04G_exists_collarData`, `swarmW04G_exists_stage3CleanDualOutput`, `swarmW04G_whitneyDiscObligation` | Selects per-pair `(b_W k, b_W_K k, outerCollar k, Wd k)` via choice, establishes `LocallyFinite` from `F.toSwarmW04EGPFamily.lf_of_anchor`, packages `SwarmW04FCollarData F b_W`, and invokes `swarmW04F_stage3_of_exists_collar`. |

---

## 3. File Hashes, Sizes & Build Verification

### File Stats & SHA-256 Hashes
- **Source**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D.lean`
  - **Lines**: `1744`
  - **SHA-256**: `fa66e885e50be07b004caac04dd0ccfa72c8e72e4ad1cc97ec8a8601ce1ea813`
- **Compiled `.olean`**: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D.olean`
  - **Size**: `7.7M`
  - **SHA-256**: `1186f35fabc0aeb77363ced235213e2c04defe9b8877549839edda388c050ea8`

### Single-Target Build Command & Result
```bash
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D
```
- **Exit code**: `0` (`Build completed successfully (3721 jobs)`, 12s wall time)
- **File-local errors**: `0`
- **File-local warnings**: `0`
- **Hygiene regex `\b(sorry|admit|axiom|instance)\b`**: `0` matches

### `#print axioms` Output (All 7 Audited Exports)
```text
'Poincare4DModern.Core.swarmW04G_close2CollarEmbed_bidisc_mem_thickening' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04G_outer_twist_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04G_exists_wholeFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.SwarmW04GWholeFamily.exists_pair_collar_and_whitney' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04G_exists_collarData' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04G_exists_stage3CleanDualOutput' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04G_whitneyDiscObligation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Rooted Gate Outputs (`coord_lead/tools/gate_file.sh`)

### Gate 1: `Poincare4DModern.Core.swarmW04G_exists_stage3CleanDualOutput`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D.lean 12:40:56Z sha256=fa66e885e50be07b004caac04dd0ccfa72c8e72e4ad1cc97ec8a8601ce1ea813
WALK root=Poincare4DModern.Core.swarmW04G_exists_stage3CleanDualOutput visited=54656
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmW04G_exists_stage3CleanDualOutput : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} (η_fill : Poincare4DModern.Core.ControlRadius)
  (P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι)
  (A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))),
  ∃ S, (∀ (i : ι), (S.F' i).core = (A.F i).core) ∧ ∀ (i : ι), (S.G' i).core = (A.G i).core
exit=0 12:41:10Z
```

### Gate 2: `Poincare4DModern.Core.swarmW04G_exists_collarData`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D.lean 12:41:25Z sha256=fa66e885e50be07b004caac04dd0ccfa72c8e72e4ad1cc97ec8a8601ce1ea813
WALK root=Poincare4DModern.Core.swarmW04G_exists_collarData visited=54580
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:41:41Z
```

### Gate 3: `Poincare4DModern.Core.swarmW04G_whitneyDiscObligation`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D.lean 12:41:25Z sha256=fa66e885e50be07b004caac04dd0ccfa72c8e72e4ad1cc97ec8a8601ce1ea813
WALK root=Poincare4DModern.Core.swarmW04G_whitneyDiscObligation visited=54602
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmW04G_whitneyDiscObligation : Poincare4DModern.Core.SwarmW02WhitneyDiscObligation
exit=0 12:41:41Z
```

---

## 5. Bonus Assessment: Instantiating `SwarmW09Stage3Package` (`09A`) from `04G` + `06C` + `07A` + `09B1`

Checking every field of `SwarmW09Stage3Package` (`BKKPR15_16Stage4_SwarmWhitney09A_CapPairingAndClearance4D.lean:1503–1553`) against `04G` + `06C` + `07A` + `09B1`:

| `SwarmW09Stage3Package` Field(s) | Status with `04G` + `06C` + `07A` + `09B1` | Exact Technical Note |
| :--- | :--- | :--- |
| `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` | **Discharged unconditionally by `04G`** | `swarmW04G_exists_stage3CleanDualOutput` (keeping `(S.F' i).core = (A.F i).core` and `(S.G' i).core = (A.G i).core`). |
| `collarDomain`, `collarExt`, `collarDomain_open`, `collarDomain_contains`, `collarExt_smooth`, `collarExt_regular`, `collarExt_eq` | **Already constructed inside `04G` Section 3** | `collarDomain _ = close2CollarDomain`, `collarExt k z = F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed r_e z))` — every one of these 7 fields is already proved verbatim as `hce_sm`, `hce_bij`, `outerCollarAnnulus_mem_close2CollarDomain`, `rfl` in `exists_pair_collar_and_whitney`. |
| `excision : P1ARelativeCollarExcision ...` | **Directly available via `Close2_01D` / `06C`** | Because `04G` uses the exact `close2CollarEmbed r_e` outer collar coordinates, `close2_relativeCollarExcision` (`Close2_01D`) applies directly to `(S.outerCollar k).collarMap '' outerCollarClosedHalf` with `06C`'s obstacle localization (`swarmW06C_mem_modelObstacle_iff_sheets`). |
| `whitney_transverse`, `whitney_no_triple` | **Directly available via `09B1`** | `swarmW09B_exists_crossGeneric_v4_whitneyFamily` (`09B1:3005`) upgrades any protected-band Whitney family to full `CrossGeneric_v4` while fixing `{bandStart k ≤ ‖p.1‖}` verbatim. |
| `inner_match`, `central_core_clear`, `foreign_core_clear`, `bandStart`, `band_regular_injective`, `band_own_clear`, `band_foreign_clear` | **Holds for `D₀` in `04G`; needs band-localized tubing (`‖u‖ < bandStart k`)** | On `04G`'s pre-tubed inner disc `D₀`, `swarmW04GHandleMap r_e` equals `close2CollarEmbed r_e ((1/2) • u, v)` identically on `{‖u‖ < 17/16, ‖v‖ < 17/16}`, which gives `inner_match` verbatim on `‖u‖ ≤ 1/2` (up to the `1/2` radial scaling `preparedInnerHandle`). To preserve `inner_match` and the `band_*` invariants after `04E8`/`04E5` tubing, the finite `F'`-hits and double points of `D₀` should be pushed/tubed strictly inside `{‖u‖ < bandStart k}` (with `bandStart k < 1/2`), using `close2CollarEmbed`'s inner injectivity and collar separation (`r_e ≤ δ_dp`). |
| `cornerSide`, `pkg : SwarmW07CliffordPackage S cornerSide`, `private_hit_room` | **Ready to wire via `07A` + `Close2_01C`** | `swarmW07BuildCliffordPackage` (`07A:2037`) builds `pkg` once paired with `Close2_01C`'s corner chart (`Φ_col k ∘ topTwistDiffeo (W k).m ∘ close2CornerEmbedUnit`, where `topTwistDiffeo (W k).m = id` near the corners `|y 1| ≥ 1/2`), giving `hQNF_own`, `hQNF_foreign`, and `hCollar_clear` directly on `04G`'s `Φ_col` charts. |
| `charts : S.OuterCollarMatchesTwistedModel`, `pushTubes : S.Stage3FramingPushoutTubes` | **Needs thinned `F'` framings (`04E1` + `Close2_03A`)** | `04G` calls `04F` with `S.F' = A.F` unchanged (which suffices for `Stage3CleanDualOutput`!). Instantiating `OuterCollarMatchesTwistedModel` + `Stage3FramingPushoutTubes` additionally requires thinning `A.F`'s framing radius (preserving `(S.F' i).core = (A.F i).core`) so `S.F'` maps into `thickModelSheetA'` / `thickModelSheetB` in `close2CollarEmbed` coordinates and avoids the inner half `{‖p.1.1.1‖ ≤ 1/2}` of `outerCollar`. |

**Summary of bonus assessment**: `SwarmW09Stage3Package` cannot be instantiated from `04G`'s bare existential `Stage3CleanDualOutput` alone (since `04F` discards `collarExt`, `Φ_col`, and `D₀`'s collar coordinates, keeps `A.F`'s unthinned framing, and `04E5`/`04E8` do not yet record `‖u‖ < bandStart k` support), **but** `04G`'s exact `SwarmW04GWholeFamily` + `close2CollarEmbed` architecture already matches every geometric coordinate system required by `06C`/`Close2_01D`, `07A`/`Close2_01C`, `09B1`, and `Close2_03A` for the unified Stage 3 → `SwarmW09Stage3Package` assembly.
