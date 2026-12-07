STATUS: REFUTED (W2OneFourPlanHyp5D unconditionally refuted in Accept/A2.lean; paused per Decision 18)

# W2-A2 — Checkpoint Report (Step 1B Helper Lane: 1→3 and 4→2 Handle Trading)

Stopped cleanly at `2026-12-05T14:56Z` in compliance with **LEAD Decision 18** (`coord_lead/W2/INTERFACE_NOTES.md:2753`), immediately after compiling the unconditional refutation `Poincare4DModern/Outer/BKKPR20_Step1_A2_Refutation5D.lean` and acceptance file `Poincare4DModern/Accept/A2.lean`, which **PASSED the lead's gate at 14:55Z** (closure 101,746 constants, strictly `[propext, Classical.choice, Quot.sound]`, no `sorryAx`). No new files or builds were started after reading Decision 18.

---

## 1. Open Residual (Replacement of Refuted Target)

- **Original W2-A2 target (REFUTED):** `Poincare4DModern.Outer.W2OneFourPlanHyp5D`
  - Definition: `Poincare4DModern/Outer/BKKPR20_Step1_W2Reduction5D.lean:184`
  - Status: **UNCONDITIONALLY REFUTED** (`Poincare4DModern.Accept.a2_refuted : ¬ Poincare4DModern.Outer.W2OneFourPlanHyp5D`).
- **Active replacement residual on the gated frontier (Step 1B sole residual):**
  - `Poincare4DModern.Outer.W2PreparedLeveledTrade5D`
  - Definition: `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`
  - Consumed by `Poincare4DModern/Accept/S1B.lean:4` (`step1B_closed : W2PreparedLeveledTrade5D → BKKPR20Step1BObligation5D_v2`, passed lead gate at 14:42Z; also wired into `Poincare4DModern/Final/Frontier_FR.lean`, passed lead gate at 14:47Z).
  - Note: S1B's intermediate fixed-wall statement `W2WallTrappedOneFourTrade5D` (`Poincare4DModern/Outer/BKKPR20_Step1_W2TradeStatement5D.lean:41`) was ALSO found obstructed by S1B's bottom-chamber color-merger theorem (`w2_no_pure23_same_walls_of_merging_bottom_colors`, `Outer/BKKPR20_Step1_W2TradeWallObstruction5D.lean:104`) and concrete mathematical countermodel (`coord_lead/W2/S1B/REPORT.md`), and has already been replaced by `W2PreparedLeveledTrade5D`.

---

## 2. Proved and Compiled (Fresh `.olean`, Zero `sorry`, Zero `instance` Declarations, Standard Axioms Only)

All 5 A2-owned `.lean` files have fresh compiled `.olean` objects in `.lake/build/lib/lean/Poincare4DModern/`, zero `sorry`, zero `axiom`, zero `native_decide`, zero `unsafe`/`opaque` tricks, zero `set_option maxHeartbeats` workarounds, and **zero `instance` declarations** (verified by grep, Decision 11).

| File | SHA-256 | Fresh `.olean` | Build Command & Log | `#print axioms` |
|---|---|---|---|---|
| `Poincare4DModern/Outer/BKKPR20_Step1_A2_ZigzagObstruction5D.lean` | `1cf84c4a9ff97eef1ff669a3cb05200f4ced4cb99e2f447b50b28b66a45d990d` | FRESH | `lake build Poincare4DModern.Outer.BKKPR20_Step1_A2_ZigzagObstruction5D` (3709 jobs, exit 0) | `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Outer/BKKPR20_Step1_A2_Euc4ModelBase5D.lean` | `87170f82ff6fe1ad901272b6c617353c3adabd33c5c7d7399c91f2e11f482a84` | FRESH | `lake build Poincare4DModern.Outer.BKKPR20_Step1_A2_Euc4ModelBase5D` (3710 jobs, exit 0) | `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Outer/BKKPR20_Step1_A2_ZigZagCurve5D.lean` | `84f36e26b7bd0d05393dd45a6ab99d4eaedeaca319b45c87beda33bacfef771f` | FRESH | `lake build Poincare4DModern.Outer.BKKPR20_Step1_A2_ZigZagCurve5D` (3711 jobs, exit 0) | `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Outer/BKKPR20_Step1_A2_Refutation5D.lean` | `d6cee042b009e0fe9d07623ba2a461931f296f7b6944b69faea6f9321a91ac7f` | FRESH | `lake build Poincare4DModern.Outer.BKKPR20_Step1_A2_Refutation5D` (3712 jobs, 19s, exit 0, 0 warnings) | `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Accept/A2.lean` | `ff76e822010371bbbaf782580e197ea00fd9bc4cbc87a1fc75f4554140f8afa7` | FRESH | `lake build Poincare4DModern.Accept.A2` (`coord_lead/W2/A2/build-accept-pause-final.log`, 3713 jobs, exit 0, 0 warnings) | `[propext, Classical.choice, Quot.sound]` |

### Key Compiled Theorems & Exact Statements

1. **Acceptance Theorem (`Poincare4DModern/Accept/A2.lean:21`):**
   ```lean
   theorem Poincare4DModern.Accept.a2_refuted :
       ¬ Poincare4DModern.Outer.W2OneFourPlanHyp5D :=
     Poincare4DModern.Outer.a2_not_w2OneFourPlanHyp5D
   ```
   Exact `#print axioms` output (from `coord_lead/W2/A2/build-accept-pause-final.log`):
   - `'Poincare4DModern.Outer.a2RefVTotal_inner_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]`
   - `'Poincare4DModern.Outer.a2RefX_spread_le_ten' depends on axioms: [propext, Classical.choice, Quot.sound]`
   - `'Poincare4DModern.Outer.a2RefS_hasZigZag' depends on axioms: [propext, Classical.choice, Quot.sound]`
   - `'Poincare4DModern.Outer.a2_not_w2OneFourPlanHyp5D' depends on axioms: [propext, Classical.choice, Quot.sound]`
   - `'Poincare4DModern.Accept.a2_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]`

2. **Zig-Zag Plan Obstruction (`Poincare4DModern/Outer/BKKPR20_Step1_A2_ZigzagObstruction5D.lean`):**
   - `a2ZigZagHeightEven k := 1 - 9 / (10 * k + 100)`, `a2ZigZagHeightOdd k := 1 - 10 / (10 * k + 100)`
   - `HasIndex1ZigZagTail5D_A2 S` — infinite zig-zag chain of index-1 critical points `p (2k+1) → p (2k), p (2k+2)` at heights accumulating strictly from below at `1`, with `r_sm (p n) → ∞`.
   - `a2_not_w2SurgeryPlan_pure23_of_zigZag_5d : HasIndex1ZigZagTail5D_A2 S → ¬ W2SurgeryPlan5D W2Pure23 S C` (preserved across every `edit` and `cancel` layer of pairwise-disjoint `FlowBoxBarrierData5D`).

3. **Concrete Euclidean 4D Base & Morse Toolkit (`Poincare4DModern/Outer/BKKPR20_Step1_A2_Euc4ModelBase5D.lean`):**
   - `a2Euc4Delta`, `a2Euc4Equiv`, `a2Euc4EndData`, `a2Euc4Wctrl`, `a2Euc4Rsm` (`r_sm(x, t) = √(‖x‖² + 1/100)`), `a2Euc4Rsm_lipschitz`, `a2Euc4HasControlledEndPaths`.
   - **Important downstream reuse:** S1B (`W2TradeCounterCriterion5D`) and A1 (`BKKPR20_Step1_A1_FixedWallCountermodel5D.lean`) actively import `a2Euc4Wctrl` and `a2Euc4Rsm`. Do NOT change their signatures.
   - `a2LiftFun`, `a2LiftVF`, `a2LiftVF_lieDeriv_eq`, `a2LiftVF_vertical_of_eq`, `a2LiftVF_isIntegralCurve_of_z`, `a2_index_of_diag_hessian`, `a2LocalBirth12Fun`, `a2GradLocalBirth12Fun`, `a2Birth12BlendedVF`, `a2HeightReparam`.

4. **Connecting Link Profiles & Tube Field (`Poincare4DModern/Outer/BKKPR20_Step1_A2_ZigZagCurve5D.lean` + `BKKPR20_Step1_A2_Refutation5D.lean`):**
   - `a2_exists_link_profile`: smooth ascending connecting arcs `γ_m` on each slab `x₀ ∈ (2m, 2m+2)` matching the exact local `(1,2)` birth gradients near endpoints and strictly ascending along `a2RefGradF0`.
   - `a2RefVTotal_inner_nonneg`: glued global vector field strictly ascending off `{a2RefP n, a2RefQ n}`.
   - `a2RefX_spread_le_ten`: uniform spread bound `|a2Euc4Rsm (γ b) - a2Euc4Rsm (γ a)| ≤ 10` proved via 1D weak alternating barriers (`a2_upper_barrier_Icc` / `a2_lower_barrier_Icc`) at `x₀ = 4k+1` (`v₀ ≤ 0`) and `x₀ = 4k+3` (`v₀ ≥ 0`).
   - `(a2RefS, a2RefC)`: complete smooth `BoundedSpreadMorseStructure5D` + `BoundedSpreadBoundaryCollar5D` satisfying `W2No05`, `HasControlledEndPaths5D 1`, `W2CollarVertical5D`, and `HasIndex1ZigZagTail5D_A2`.
   - `a2_not_w2OneFourPlanHyp5D : ¬ Poincare4DModern.Outer.W2OneFourPlanHyp5D`.

---

## 3. IN PROGRESS, NOT COMPILED

**NONE.** Every file touched or created by W2-A2 compiles cleanly with fresh `.olean` objects and zero `sorry`.

---

## 4. Statements Found False and Their Replacements

1. **`Poincare4DModern.Outer.W2OneFourPlanHyp5D`** (`Outer/BKKPR20_Step1_W2Reduction5D.lean:184`) — **PROVED FALSE (UNCONDITIONALLY COMPILED)** in `Poincare4DModern/Accept/A2.lean : a2_refuted`.
   - Root cause: `W2SurgeryPlan5D` requires finitely many layers of pairwise-disjoint `FlowBoxBarrierData5D` boxes; an infinite chain of connected index-1 critical points with bounded spread cannot be separated into finitely many disjoint flow boxes.
2. **`Poincare4DModern.Outer.W2WallTrappedOneFourTrade5D`** (`Outer/BKKPR20_Step1_W2TradeStatement5D.lean:41`) — **OBSTRUCTED / RETIRED BY S1B** (14:33Z).
   - Root cause: demanding `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut` for a pure-2/3 output contradicts merging clopen bottom components in a backward-trapping chamber (`Even (n+R)`), proved conditionally in S1B's `w2_no_pure23_same_walls_of_merging_bottom_colors` (`BKKPR20_Step1_W2TradeWallObstruction5D.lean:104`) and mathematically refuted by S1B's `t`-dependent radial bump model (formalization owned by A1).
   - **Active Replacement:** **`Poincare4DModern.Outer.W2PreparedLeveledTrade5D`** (`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`), which applies A5's gated same-leveling (`Accept/A5e.lean`) *before* trading and asks for a `BoundedSpreadMorseStructure5D` + `BoundedSpreadBoundaryCollar5D` output preserving `Wctrl` and `r_sm` (without fixing strict walls).

---

## 5. Believed / Designed But NOT Compiled (Marked Explicitly as NOT COMPILED)

1. **[NOT COMPILED] Dual upper-chamber obstruction on fixed-wall index-4 trading:**
   - Mirroring `BKKPR20_Step1_W2TradeWallObstruction5D.lean` via S1B's already-compiled `W2DirectedMorseData5D.reverse S` (`BKKPR20_Step1_W2DirectedSlabRegular5D.lean:75`), `w2_directed_reverse_wall_signs` (line 252, `Odd (n+R)`), `exists_w2_bottom_clamp_for_reverse_slab` (`BKKPR20_Step1_W2UpperGrounded5D.lean:36`), and `w2_directed_extend_slab_color_of_regular_band` / `w2_directed_extend_slab_color_or_merging_singleLevel` (`BKKPR20_Step1_W2DirectedSlabColorGap5D.lean:81,102`), every clopen partition of `{u : U // cappedTop U u ∈ slabWindow S n R}` extends to `slabWindow S n R` if there are no index-4 critical points in `slabWindow S n R`. Hence an ascending chamber merging two clopen top components also obstructs fixed-wall `W2WallTrappedTradeMove5D (4 : Fin 6) d` (confirming S1B's 14:25Z shift away from fixed-wall index-4 trades).
2. **[NOT COMPILED] Concrete Decision 8/9 & Decision 17 §5 non-vacuity witness for `W2PreparedLeveledTrade5D`:**
   - Decision 17 §5 requires a compiled non-vacuity witness of the INPUT to `W2PreparedLeveledTrade5D` (a same-leveled, cap-free, no-0/5 `WallTrappedSelfIndexedStructure` with `CappedBoundaryCollarData5D` and `HasControlledEndPaths5D 1`, ideally with nonempty index-1 and index-4 critical points at exact heights `1` and `4`).
   - Straightforward to construct on `CappedCylinder (Set.univ : Set Euc4)` following `BKKPR20_Step1_A5_SameLevel_NonVacuity5D.lean`: start from `exists_w2_no05_capFree_wallTrapped_topShellPaths_5d`, optionally insert local `(1,2)` and `(3,4)` births inside a wall-free interior open set `W_nbd` (using `a2LocalBirth12Fun` / reflected `(3,4)` birth or `exists_local_23_birth_in_regular_open_5d`), then run gated `Accept.a5e_closed` to place all critical points at exact integer levels while preserving `W2No05`, `W2CapFreeSlabs5D`, and `HasControlledEndPaths5D 1`.
3. **[NOT COMPILED] Reflected upper 4→2 trading geometry for `W2PreparedLeveledTrade5D`:**
   - Per S1B's 14:25Z guidance and `coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md`, S1B has already compiled the lower 1→3 bounded-spread building blocks (`BKKPR20_Step1_W2TradeBirthBoundedAssembly5D.lean`, `W2TradeBirthBoundedRaw5D.lean`, `W2TradeBirthHeightShift5D.lean`, `W2TradePairHeight5D.lean`, `W2TradeHeightSchedule5D.lean`, `W2TradeRadialSchedule5D.lean`, `W2TradeDiscBottomBridge5D.lean`, `W2TradeDiscLowerDescent5D.lean`, `W2TradeDiscProjection5D.lean`, `W2TradeMiddleHomotopy5D.lean`).
   - Applying `W2DirectedMorseData5D.reverse` (`5 - F, -X, 5 - idx` on the SAME `CappedCylinder U`) mirrors every lower 1→3 lemma to the upper 4→2 half: bounded raw 4→2 assembly (`w2_finish_raw_bounded_four_to_two_trade_A2`), ascending flow to the top collar (`w2_exists_trade_ascend_to_top_A2`), controlled upper bridge (`w2_exists_trade_upper_bridge_A2` via `hEnd.hTop`), and backward flow projection past index-3/4 critical points (`w2_exists_trade_backward_projection_A2`).
   - The genuine open geometric core shared by both 1→3 and 4→2 (NOT yet proved in either lane) is detailed in `coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md`: controlled circle isotopy on the middle level (replacing the birth circle with the belt-crossing loop avoiding lower/upper 2D traces), compact birth + height shift + unique 1/2 (resp. 3/4) connector cancellation, and scheduled non-strict spread assembly via `w2_spread_of_height_scheduled_gap_blocks`.

---

## 6. Single Next Step on Resume

1. **First (small, immediately needed by Decision 17 §5):** Compile the concrete Decision 8/9 non-vacuity witness for `W2PreparedLeveledTrade5D`'s input (with actual index-1 and index-4 critical points at heights `1` and `4` on `CappedCylinder (Set.univ : Set Euc4)`), following the pattern of `Poincare4DModern/Outer/BKKPR20_Step1_A5_SameLevel_NonVacuity5D.lean`.
2. **Then (substantive geometry, coordinated with S1B's `coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md`):** Build the reflected upper 4→2 local trade module (mirroring S1B's lower 1→3 pipeline via `W2DirectedMorseData5D.reverse` on `CappedCylinder U`), starting from the bounded raw 4→2 assembly + upper bridge + backward projection, and joining S1B on the middle-level circle isotopy and scheduled spread assembly to close `W2PreparedLeveledTrade5D`.
