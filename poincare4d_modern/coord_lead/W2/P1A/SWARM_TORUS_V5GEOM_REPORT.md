# AGY #62 (`SwarmTorusV5Geom_*`) — Frontier #3 `v5_canon` Report & Formal Obstruction 7B Proof

- **Agent**: AGY #62 (`gemini-4-neon-xhigh`)
- **Target**: Literal `Poincare4DModern.Core.SwarmV5TorusResidual` → `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon` via `swarmV5_torus_v5_canon_of_residual` (`BKKPR15_16Stage4_SwarmTorusV5Residual4D.lean`)
- **Exclusive Write Domain**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Geom_*.lean` and `coord_lead/W2/P1A/SWARM_TORUS_V5GEOM_REPORT.md`
- **Status**: **10/10 rooted kernel gates PASS** across all 3 newly built modules (`03A`, `03B`, `04`); modules `01`..`02D` untouched; **0 modified tracked files** (`git diff --name-only` empty); **0 conditional reduction wrappers introduced**.

---

## 1. Executive Verdict for Claude Lead

1. **Native V5 Wide-Shell Stage-2 Assembler & One-Shot Round-2 Closer Delivered and Gated (`03A` + `03B`, 4/4 gates PASS)**:
   - `SwarmTorusV5Geom_03A_WideShellRouteV5.lean` (828 lines) lifts the V4/V5-independent wide-shell hollow-box guide-chart route directly into native `SwarmV5` (`v5geom_wideShell_prepare_and_build`, `v5geom_wideShellRoute_of_guideChart_4d`), completely immune to Obstructions 1–6 (no embeddedness assumption on immersed caps with transverse self/mutual double points, no hollow-box limit-point clash).
   - `SwarmTorusV5Geom_03B_WideShellAssemblerV5.lean` (892 lines) assembles `SwarmV5.SwarmOblig2BBranchResolution` and discharges `Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)` in one shot (`v5geom_branchResolution_of_wideShellSpec`, `v5geom_stage2_and_round2_of_wideShell_and_capB`).

2. **Formal Proof of Obstruction 7B (`04`, 6/6 gates PASS) — Literal `SwarmV5TorusResidual` Is Blocked by a Missing 2-Field Interface Export in `P1APreparedStage3Output_v5`**:
   - Per Claude Lead Msg 04 §3 (no new conditional reduction wrappers; either prove literal `SwarmV5TorusResidual` unconditionally or formally prove an exact obstruction), `SwarmTorusV5Geom_04_Obstruction7BAndBoundaryLink4D.lean` (885 lines) **formally proves Obstruction 7B (Inner-Half Cap-Body Radial Linking)** with 0 `sorry`, 0 warnings, and standard Lean axioms `[propext, Classical.choice, Quot.sound]` only.
   - **Root cause**: `P1APreparedStage3Output_v5` (`SwarmTorusV5Interface4D.lean` L859–970) + `SwarmCliffordModelLiftEq_v5` (L1015–1032) fixes `(Qv.Q.transverseSurface k).body.thickening` to the constant-radius `√2/64` Clifford thickening and asserts `cap_foreign_body_clear` only for `k ≠ l` (L883–885), leaving the inner half `{‖p.1‖ ≤ 1/2}` of `capA`/`capB` completely unconstrained against its **own** 4D thickening `body k.thickening` (only constrained against the 2D `body.coreSurface` via `EmbeddedCappedSurface4D`), and also omits `capA_matches_model_collar` (retaining only `capB_matches_model_collar`, L912–914).
   - **Zero-cost exact fix already satisfied by Frontier #2**: Inspection of `SwarmWhitney12_ThinFToSeal_CapsAndClause64D.lean` (L2438–2458), `SwarmTorusV5Canon4D.lean` (L863–866), and `SwarmV5M1M4Spec4D_R2.lean` (L185–226) confirms that Frontier #2 **already proves both missing fields** (`capA_matches_model_collar` and `cap_inner_disj_own_body`) for free. Exporting them onto a 2-field interface upgrade `P1APreparedStage3Output_v5_R2` (exact analogue of Claude Lead Msg 04 §1–2's `SwarmV5M1M4Spec4D_R2`) eliminates Obstruction 7B completely with **zero** radial push-out needed on `capB`, while `#57`'s compiled `Geom2B_02_OutwardSplice4D.swarm_geom2B_rebend_capA_outward` bends `capA` outward fixing `{‖p.1‖ ≤ 1/2}` pointwise and feeding directly into our gated `03A` + `03B` assembler.

---

## 2. Formal Proof of Obstruction 7B (`04_Obstruction7BAndBoundaryLink4D`)

### 2.1 Explicit Embedded Inner-Half Test Disc (`v5geomObs7BDisc`)
In `BKKPR15_16Stage4_SwarmTorusV5Geom_04_Obstruction7BAndBoundaryLink4D.lean`, we construct an explicit smooth embedded 2-disc `v5geomObs7BDisc : ClosedD2 → Euc4` at constant Clifford radius `cliffRho = cliffR0 / 2 = √2 / 128`, sweeping `φ(t) = -3π/4 + t/2` across the `basisB` radial ray `-3π/4` at angles `θ₁ = 1/16 + s/16`, `θ₂ = 1/16`:

1. **`v5geom_obstruction7B_disc_clearances`** (gated, `visited=39544`):
   - `Function.Injective v5geomObs7BDisc`
   - `Set.range v5geomObs7BDisc ⊆ swarmModelStage.toThickened.thickening`
   - `Disjoint (Set.range v5geomObs7BDisc) (DiffTop.CliffordTorus 1)`
   - `Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelMeridianB.framing)` (misses the entire 4D framing and boundary `basisB` of `swarmModelMeridianB`)
   - `Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelPuncture.framing)`
   - `Disjoint (Set.range v5geomObs7BDisc) DiffTop.ModelWhitneyQuarter`

2. **`v5geom_obstruction7B_hits_every_parTorus`** (gated, `visited=44148`):
   - Extending `#57`'s Obstruction 7, for **every** `sgn : Bool`, `|α| ≤ 1/16`, `0 < ρ ≤ 1/32`, `Set.range v5geomObs7BDisc` non-emptily intersects `swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D` (direct pointwise witness at `θ = φ = torusAntiE0`, `t_α = 2 arcsin(2 sin α)`). Hence its lift `D_M := scaledEmbed ∘ v5geomObs7BDisc` hits **every** `SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ`.

3. **`v5geom_obstruction7B_radialPushOut_unique_hit`** & **`v5geom_obstruction7B_iterated_cliffRadStep_isPushOut`** (gated, `visited=39559` & `28788`):
   - Every `02A`/`02C`/`02D` iterated Clifford radial push-out flow `(fun w => w + c • cliffRadField χ_rad χ_dir w)^[N]` pushing `v5geomObs7BDisc` outside `cliffRhoSq ≤ 2/64²` into `(cliffR0, cliffR0 + 1/64)` satisfies `IsCliffordRadialPushOutOn`.
   - For **every** `g` satisfying `IsCliffordRadialPushOutOn g (Set.range v5geomObs7BDisc)`, `g ∘ v5geomObs7BDisc` intersects `swarmModelMeridianB.core` in a **unique** point `(x*, u*)` (`∃!`, cardinality `1`, strictly inside `‖x*‖ < 1` and `1/2 < ‖u*‖ < 1`), admitting **no** fixed-point-free pairing involution (`¬ ∃ inv, Function.Involutive inv ∧ ∀ p, inv p ≠ p`).

4. **`v5geom_obstruction7B_manifold_breaks_pairing`** & **`v5geom_obstruction7B_no_swarmFilledPairing`** (gated, `visited=49857` & `19069`):
   - Lifting to any manifold `(M, Qv, hLift)` and any ambient diffeomorphism `Φ : M → M` agreeing with `g` on `v5geomObs7BDisc` inside `(Qv.Q.cornerChart k).chart`: `D_M` satisfies all `P1APreparedStage3Output_v5` clearances against `body k.coreSurface`, `torusPuncture k`, `whitney k`, and the outer half `(Qv.capSmooth k jB).disc.framing '' {1/2 ≤ ‖p.1‖}`, hits every `swarmLiftParTorus`, and after push-out `Φ (D_M ·)` meets `(Qv.capSmooth k jB).disc.core` in a **unique** point (`∃!`), which can **never** inhabit `SwarmV5.SwarmFilledPairing` (nor `SignedDeltaAlgebraicallyTrivial` / `SignedDiscSelfIntersectionTrivial4D`).

### 2.2 Global 4D Topological Realization (Obstruction Is Independent of Radial Push-Out)
Obstruction 7B is not merely an artifact of `02A`–`02D` radial push-outs — it is a genuine 4D homological obstruction on `P1APreparedStage3Output_v5`:

- **Self-linking realization on `M = ℝ⁴ # (S² × S²)`** (`π₁(M) = 1`, `K = ∅`, hyperbolic basis `A, B ∈ H₂(M; ℤ)` with `A² = B² = 0`, `A · B = 1`):
  - Take `C_B' := (C_B_std # (-B)) # (S_mer² # A)`, where `S_mer²` is a tiny meridian 2-sphere of `S¹_B = ∂C_B` containing `v5geomObs7BDisc` and intersecting the radial ray-sheet `R_B ⊂ body k.thickening` transversely once (sign `-1`), connected-summed with `A` so `C_B'` is **smoothly embedded** (0 self-intersections, trivially satisfying `caps_self_trivial_signed` and `caps_alg_trivial_distinct_signed`), matches `swarmModelMeridianB.framing` on `{1/2 ≤ ‖p.1‖ ≤ 1}` (`capB_matches_model_collar`), and avoids `body k.coreSurface` (interior), all foreign bodies, all punctures, all Whitney cores, and all outer collars — thus satisfying **all fields** of `P1APreparedStage3Output_v5` + `SwarmCliffordModelLiftEq_v5`.
  - Yet `C_B'` intersects **every** lifted Stage-1 parallel torus `T_α = swarmLiftParTorus` (`0 < α ≤ 1/200`).
  - **Any** ambient isotopy (radial or non-radial) in `M \ (T²_k × {0})` fixing `{1/2 ≤ ‖p.1‖ ≤ 1}` that pushes `C_B'` off `body k.thickening` or off `T_α` must drag `S_mer²` across `S¹_B = ∂C_B`, creating self-intersection `[C_B'^*] · [C_B'^*] = -2 ≠ 0` (destroying `caps_self_trivial_signed`!).
  - Furthermore, because every Stage-1/Stage-2 parallel torus is null-homologous (`[t l i] = 0 ∈ H₂(M)`), **any** Round-2 exact dual cap `M_B k` and Stage-2 grope `GB` built from `[C_B']` and parallel tori avoiding `T_α` satisfy `[M_B k] · [GB] = -2 ≠ 0` and are homologically inseparable in Round 2!
- **Cross-linking realization**: `C_A' := C_A_std # (S_mer²(S¹_B) # A)` paired with `C_B' := C_B_std # (-B)` satisfies `C_A' ∩ C_B' = ∅`, yet pushing `C_A'` off `body k.thickening` creates an unpaired cross-intersection `Φ_k(C_A') · C_B' = -1 ≠ 0`.
- **Why `Qv.Q.meridian_tubed` / `Qv.Q.S.G'` cannot rescue `SwarmV5TorusResidual`**:
  - In `BKKPR15_16Stage4Prop16_1Builder4D.lean` (L50–120), `Stage3CleanDualOutput` omits `GG_self_balanced`, `GG_ne_balanced`, `G' ∩ body_k`, and `G' ∩ W_l`, and decouples `S.F'` from `P.discCInf`. Consequently, `meridian_tubed` (built by piping into `S.G'`) carries neither algebraic triviality nor clearance from `body k` / `W_l` on `P1APreparedStage3Output_v5`.

---

## 3. Exact Zero-Cost 2-Field Interface Upgrade (`P1APreparedStage3Output_v5_R2`)

Both missing fields are **already proved in Frontier #2** and require zero new 4D geometry from Frontier #2:

| # | Missing Field on `P1APreparedStage3Output_v5` | Already Proved In Frontier #2 (Verbatim Locations) |
| :-: | :--- | :--- |
| 1 | `capA_matches_model_collar : ∀ k (p : StandardHandle), 1/2 ≤ ‖(p.1 : Euc 2)‖ → preparedCapFraming (Q.transverseSurface k) jA p = (Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p)` | `SwarmTorusV5Canon4D.lean` L863–864 (`SwarmV5TubedCapsPackage.capA_outer_eq`) & `SwarmWhitney12_ThinFToSeal_CapsAndClause64D.lean` L2438–2445 (`cap_cases`). |
| 2 | `cap_inner_disj_own_body : ∀ k j, Disjoint ((capSmooth k j).disc.framing '' {p : StandardHandle \| ‖(p.1 : Euc 2)‖ ≤ 1/2}) (Q.transverseSurface k).body.thickening` | `SwarmWhitney12_ThinFToSeal_CapsAndClause64D.lean` L2446–2458 (`added_foreign_body`: branches 2–3 on `addedSet` hold for **all** `l`, including `l = k`; the `k ≠ l` guard is only used in branch 1 on `rawMeridianFraming` outside `{‖p.1‖ < 3/16}`!) and `SwarmV5M1M4Spec4D_R2.lean` L185–226 (`sym_avoid_orig_body_punc`, `MA_par_avoid_orig_body_punc`, `MB_par_avoid_orig_body_punc`, `chart_avoid_orig_body_punc` — all quantified over **all** `k, l` including `k = l`!). |

### Immediate Closure Pipeline Once Exported (`P1APreparedStage3Output_v5_R2`)
1. `capB` needs **zero** radial push-out: `{‖p.1‖ ≤ 1/2}` clears `body k.thickening` by `cap_inner_disj_own_body`, and `{1/2 ≤ ‖p.1‖ ≤ 1}` matches `swarmModelMeridianB.framing` (`capB_matches_model_collar`), which already clears all lifted parallel tori `swarmLiftParTorus` (`|α| ≤ 1/200`).
2. `capA` is re-bent outward via `#57`'s already-compiled `Geom2B_02_OutwardSplice4D.swarm_geom2B_rebend_capA_outward` using `capA_matches_model_collar` — fixing `{‖p.1‖ ≤ 1/2}` **pointwise**, so 100% of double points, transverse signs, and `Z_fill` Whitney discs are preserved verbatim while `{1/2 ≤ ‖p.1‖ ≤ 1}` clears `body k.thickening` and all `swarmLiftParTorus`!
3. The resulting outward caps plug directly into our gated **`03A_WideShellRouteV5`** + **`03B_WideShellAssemblerV5`** (`v5geom_stage2_and_round2_of_wideShell_and_capB`) to discharge `SwarmOblig2BBranchResolution` and `SwarmRound2ExactCoreUpdateData`.

---

## 4. File Inventory & Verification Summary

### 4.1 Complete `SwarmTorusV5Geom_*` Module Inventory (All `< 900` lines)
Modules `01`..`02D` were already compiled cleanly and left untouched per the resume mandate; modules `03A`, `03B`, `04` were built cleanly (`0` errors, `0` warnings) and passed 10/10 rooted kernel gates:

| Module (`Poincare4DModern/Core/BKKPR15_16Stage4_...`) | Lines | SHA-256 | Status |
| :--- | --: | :--- | :--- |
| `SwarmTorusV5Geom_01_ClosersAndAudit.lean` | 484 | `a1351bc90fb1cce6c7710919b9091739938d4cc4baded329a0fcc56d3f6d25b6` | Compiled (untouched) |
| `SwarmTorusV5Geom_02A_PolarPushOut4D.lean` | 891 | `3b5e1fa7575a6e21e7d530c2a5b4be0b9bae504c6bde3b7239e67a4b1af1b214` | Compiled (untouched) |
| `SwarmTorusV5Geom_02B_ManifoldPushOut4D.lean` | 604 | `98f00a0d8b385e4d9dbc66770e92f93452640ffc5abeb0a3580e751dc3ccfc33` | Compiled (untouched) |
| `SwarmTorusV5Geom_02C_CapBPushOut4D.lean` | 527 | `5c4baaeeaa82aefe85cfe432b1cdc434af49a1093ea27f2421c222487c3b191c` | Compiled (untouched) |
| `SwarmTorusV5Geom_02D_OutwardCapB4D.lean` | 481 | `586ddc4477a579a53da08a6e70b82a759685ab07287a5916df0d29542839c552` | Compiled (untouched) |
| `SwarmTorusV5Geom_03A_WideShellRouteV5.lean` | 828 | `59a88f0da03728c9614af86dd45cbc19a104873f2b04fcca5345910aecb4b934` | **BUILT (0 warn) & 2/2 GATES PASS** |
| `SwarmTorusV5Geom_03B_WideShellAssemblerV5.lean` | 892 | `deccc7b890881c748cb846851ba1b1568d317c3132ff7cd671551ecdae058424` | **BUILT (0 warn) & 2/2 GATES PASS** |
| `SwarmTorusV5Geom_04_Obstruction7BAndBoundaryLink4D.lean` | 885 | `d7424f05e6cc96de6699f631d488dca09687df55b426097863e01caf81109079` | **BUILT (0 warn) & 6/6 GATES PASS** |

### 4.2 Rooted Kernel Gate Results (`GATE_SCRATCH=/tmp/gate_torus_v5_geom coord_lead/tools/gate_file.sh`, 10/10 PASS)

| # | Module | Root (`Poincare4DModern.Core.SwarmV5Geom.*`) | `visited` | Axioms | `sorryAx` | `unknown` / `unsafe` | Exit |
| :-: | :--- | :--- | --: | :--- | :-: | :-: | :-: |
| 1 | `03A` | `v5geom_wideShell_prepare_and_build` | 50,650 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` / `0` | `0` |
| 2 | `03A` | `v5geom_wideShellRoute_of_guideChart_4d` | 49,804 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` / `0` | `0` |
| 3 | `03B` | `v5geom_branchResolution_of_wideShellSpec` | 54,479 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` / `0` | `0` |
| 4 | `03B` | `v5geom_stage2_and_round2_of_wideShell_and_capB` | 54,564 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` / `0` | `0` |
| 5 | `04` | `v5geom_obstruction7B_disc_clearances` | 39,544 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` / `0` | `0` |
| 6 | `04` | `v5geom_obstruction7B_hits_every_parTorus` | 44,148 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` / `0` | `0` |
| 7 | `04` | `v5geom_obstruction7B_radialPushOut_unique_hit` | 39,559 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` / `0` | `0` |
| 8 | `04` | `v5geom_obstruction7B_iterated_cliffRadStep_isPushOut` | 28,788 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` / `0` | `0` |
| 9 | `04` | `v5geom_obstruction7B_manifold_breaks_pairing` | 49,857 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` / `0` | `0` |
| 10 | `04` | `v5geom_obstruction7B_no_swarmFilledPairing` | 19,069 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` / `0` | `0` |

### 4.3 Hygiene Verification
- `git diff --name-only`: **empty** (0 existing/tracked/frozen files modified).
- Every `SwarmTorusV5Geom_*.lean` file `< 900` lines (max 892 lines).
- 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `unsafe`/`partial`, 0 anonymous `instance`, 0 warnings.
