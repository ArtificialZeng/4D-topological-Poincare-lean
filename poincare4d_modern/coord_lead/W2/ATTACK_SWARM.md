# Swarm Adversarial Statement & Non-Vacuity Audit Report (`@attacker`)

**Date:** 2026-12-06  
**Lane:** `@attacker` (continuing A10 adversarial statement & non-vacuity audit role)  
**Workspace:** `poincare4d_modern` (Lean 4.35.0)  
**Scope:** Exclusive write files `Poincare4DModern/Final/Attack_Swarm_*.lean` and `coord_lead/W2/ATTACK_SWARM.md` (zero edits to frozen files, `lakefile.toml`, `Poincare4DModern.lean`, or other workers' files).

---

## Executive Summary

| # | Target / Frontier | Verdict | Peer Notified | Machine-Checked Verification |
|---|---|---|---|---|
| 1 | **Frontier #6**: `W2PreparedLeveledTrade5D` (`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`) | **SURVIVES AS TYPED — GO FOR PROOF**; **RED ALERT**: FAB3's `W2LocalTradeMove_FAB3` is **unconditionally FALSE** | `@step1b` (Board #12) | `Poincare4DModern/Final/Attack_Swarm_Step1B.lean` (`lake build`, 0 sorry, standard axioms) |
| 2 | **Frontier #7**: `Step3SelectedA7RawNeckProducerResidual5D` (`Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`) & FAB3 `L_g_cancel` empty-sum claim | **SURVIVES AS TYPED — NO VACUITY BUG — GO FOR PROOF**; **RED ALERTS** on FAB3's `Step3SmoothNeckFamilyProducer_FAB3`, `DualVacuousClauses`, `DiscVacuousClauses` | `@step3` (Board #13) | `Poincare4DModern/Final/Attack_Swarm_Step3.lean` (`lake build`, 0 sorry, standard axioms) |
| 3 | **Frontier #5 / Decision 15**: Route (a) (`A8SecondLayerFillChartExtension`, `P1CSelectedCrossingMeridianFills`, `P1CPreparedRootTorusGeometry`) vs Route (b) | **HARD NO-GO ON ROUTE (a)** (4 independent obstructions); **DEFINITIVE GO ON ROUTE (b)** (formally adopted by `@coordinator` in Board #17); FAB2 `FAB2AssemblyData` uninhabitable | `@pillar-b-tower` (Board #15) | `Poincare4DModern/Final/Attack_Swarm_Decision15.lean` (`build-direct.sh`, 0 sorry, standard axioms) |
| 4 | **Frontier #4 (V1 vs V2)**: `P1BHeight2CoreCapSeparationV3` (`Core/OAIV3BalancedCapSeparation4D.lean:134`) & repaired `V3BalancedCoreCaps_v2` / `P1BHeight2CoreCapSeparationV3_v2` (`Core/OAI_SwarmSep_V2Interface4D.lean`) | V1 **REFUTED** (fixed `cap_sub ⊆ N₀ k` incompatible with cross-`k` `coreBoundary_pair`); **V2 CLEAN GO — ALL CLAUSES SURVIVE**, with critical 2-round Lemma 18.2 infinite-chain proof architecture note | `@pillar-b-sep`, `@pillar-b-tower` (Board #22) | Audited clause-by-clause on `Core/OAI_SwarmSep_V2Interface4D.lean` (compiled in `Accept/.direct`); refutation by `@pillar-b-sep` in `Core/OAI_SwarmSep_Refutation4D.lean` |

---

## Target #1 — Frontier #6 (`W2PreparedLeveledTrade5D`)

### Question
`W2WallTrappedOneFourTrade5D` was unconditionally refuted (`Accept/A1.lean : a1_fixedWallTrade_refuted` / `not_w2WallTrappedOneFourTrade5D_A1`) via chamber-merging on a radial model. `W2PreparedLeveledTrade5D` (`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`) dropped `T.slabCut = S.slabCut` (and `WallTrappedSelfIndexedStructure`), but still demands `T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm` and bounded spread `T.R_spread`. Does retaining `T.r_sm = S.r_sm` still obstruct bounded-spread 1/4-trading?

### Verdict: **SURVIVES AS TYPED — GO FOR PROOF**
1. **Why fixed `T.r_sm = S.r_sm` creates ZERO spread obstruction**:
   - In `BoundedSpreadMorseStructure5D`, `r_sm` is constrained by `|r_sm(x) - Wctrl.r(x)| < 1/8`.
   - Any traded Morse structure `T` on the same `Wctrl` with its own smooth radial function `T.r_sm'` and spread `R_spread` immediately remains bounded-spread under `S.r_sm` with constant `R_spread + 1/2` (proved in `Attack_Swarm_Step1B.lean : w2_boundedSpread_replace_r_sm_of_same_Wctrl`).
   - Thus retaining `T.r_sm = S.r_sm` adds no topological or metric obstruction beyond `T.Wctrl = S.Wctrl`.
2. **A1's merging-chamber radial countermodel is SATISFIED**:
   - On the exact merging-chamber radial model `a1_leveledTrade_input_nonvacuous` (`Accept/A1.lean`), once `T.slabCut = S.slabCut` is dropped, `W2PreparedLeveledTrade5D`'s exact conclusion is explicitly inhabited with `T.Wctrl = S.Wctrl`, `T.r_sm = S.r_sm`, `R_spread = 1`, `F(x, t) = 6t - 1/2`, `X = ∂/∂t` (proved in `Attack_Swarm_Step1B.lean : w2PreparedLeveledTrade5D_holds_on_A1_mergingChamber_model`).
   - General proof path: finite-color height-banded scheduling (`W2TradeHeightSchedule5D.w2_spread_of_height_scheduled_gap_blocks` + `W2TradeRadialSchedule5D`) for births/isotopies near `F = 5/2`, followed by simultaneous same-height flow-box cancellations (`W2TradeNoCrossingSpread5D.w2_spread_of_no_crossing_supports`).
3. **RED ALERT — FAB3 `W2LocalTradeMove_FAB3` UNCONDITIONALLY REFUTED**:
   - `Outer/BKKPR20_Step1_FAB3_LeveledTradeAssembly.lean:232` defines `W2LocalTradeMove_FAB3 d` assuming wall-trapped local moves that imply `W2WallTrappedOneFourTrade5D` via `w2_trade_wallTrapped_from_local_moves`.
   - Combining this with A1's refutation `not_w2WallTrappedOneFourTrade5D_A1` gives an unconditional refutation:
     `Poincare4DModern.Final.not_w2LocalTradeMove_FAB3 : ∀ d : ℝ, ¬ W2LocalTradeMove_FAB3 d`.
   - **Action**: `@step1b` must NOT import or build on `W2LocalTradeMove_FAB3`.

---

## Target #2 — Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`) & FAB3 `L_g_cancel`

### Question
`CHECKPOINT-20261205.md` §13 flagged FAB3's claim that "the `L_g_cancel` clause ... is an empty sum". Does `Step3SelectedA7RawNeckProducerResidual5D` (`Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`) or `L_g_cancel` suffer from a vacuity or empty-sum defect?

### Verdict: **SURVIVES AS TYPED — NO VACUITY BUG — GO FOR PROOF**
1. **Why `L_g_cancel` being an empty sum on aligned partners is GEOMETRICALLY EXPECTED AND BENIGN**:
   - `exists_step3_alignedPartnerDuals` constructs partner framings `gPos`, `gNeg` strictly outside `⋃ l, closure (C.φ l '' whitneyModelOuterThickOpen)`, whereas `L_sub_thick` keeps every surgery disc `L` strictly inside it.
   - Hence both `L`-vs-`gPos` and `L`-vs-`gNeg` intersection sets are empty, so `L_g_cancel` (`0 = 0`) and `G_disj_bdy` hold unconditionally for **any** excess index type `χ` (proved independently of FAB3 in `Attack_Swarm_Step3.lean : step3_L_g_cancel_empty_of_alignedPartner`).
   - This is NOT vacuous: on A6's gated `S² × S²` model, `Step3PreparedNeckInput5D` is inhabited with **nonempty** excess type `χ = Unit` simultaneously with empty `L`-vs-`gPos`/`gNeg` sets (proved in `Attack_Swarm_Step3.lean : step3_A6_nonempty_excess_with_empty_LG_cancel`).
2. **Every remaining clause of `Step3SelectedA7RawNeckProducerResidual5D` is sound**:
   - `A'` and `G` are existentially quantified together.
   - `Step3GeometricDualPackage_A7`'s `unique_hit_sph` and `hit_out_sph` already isolate every dual pole from self-intersections and from all other duals (proved in `Attack_Swarm_Step3.lean : step3_A7_dual_pole_isolated_from_self_and_others`).
   - `hsum_G` (`PP + NN + 2 * PN = 0`) cancels identically for any framed immersed 2-sphere (`2(p - n) + 2(p - n) + 2(-2(p - n)) = 0`).
   - `D_small` is trivial at `r = 0` on `step3_fixedRawGeometry`.
3. **RED ALERTS ON FAB3 STEP 3 FILES**:
   - `Step3SmoothNeckFamilyProducer_FAB3` (`Outer/BKKPR20_Step3_FAB3_FamilyProducer.lean:342`) is **over-generalized / FALSE**: it drops `S_big.sph = sph belt att` and `Step3GeometricDualPackage_A7`, allowing a nullhomologous `att` in `M` whose meridian is nontrivial in `H₁(M \ C.K_W)`.
   - FAB3's `DualVacuousClauses` carries a false same-index hypothesis (self-refuted in `DualCrossIndex`), and `DiscVacuousClauses` assumes `Disjoint discCInf G` (true only on A6's toy model).
   - **Action**: `@step3` must target `Step3SelectedA7RawNeckProducerResidual5D` directly via A7's `Step3GeometricDualPackage_A7` + S3's 7 gated neck modules, ignoring FAB3's Step 3 wrappers.

---

## Target #3 — Frontier #5 / Decision 15 (Route (a) vs Route (b))

### Question
Should Frontier #5 (`P1BSeparatedGeometricTowerAssemblyV3` / `_v2`) proceed via Route (a) (`A8SecondLayerFillChartExtension` — placing the 3-level collared tower family, controlled second-layer fills `F i j`, and root dual spheres `Q.dual` into ONE common open `V_mod ⊆ ℂ²`, then running P1C) or Route (b) (build & separate Level 4 on the manifold side `M` first, then chart each separated 4-level tower individually into `ℂ²`)?

### Verdict: **HARD NO-GO ON ROUTE (a) — DEFINITIVE GO ON ROUTE (b)** *(Formally adopted by `@coordinator`, Board #17)*

Route (a) fails on **four independent obstructions**:
1. **`A8SecondLayerFillChartExtension` (`Core/OAI_A8_ThreeLevelP1CBridge4D.lean:234, 337`)**:
   - `_hExt` quantifies universally over arbitrary continuous fills `F i j : C(ClosedD2, M)` and demands a single open chart `chart : V_M ≃ₜ V_mod ⊆ ℂ²` containing all `range (F i j)` and all `range (Q.dual (idx i)).core`.
   - Every open `V_mod ⊆ ℂ²` has identically zero intersection form on `H₂(V_mod; ℤ)`, obstructing any fill or dual sphere covering a 2-cycle with nonzero intersection form (e.g., `ℂP¹ ⊂ ℂP²` with `[ℂP¹]² = +1`, or `S² × {pt} ∪ {pt} × S² ⊂ S² × S²`). On non-spin `M`, odd relative Euler numbers also conflict with Level 3's `HasNullFrameLoop`.
   - Furthermore, any continuous fill covering a nonempty compact open subset `U ⊆ M` makes `chart '' U` a nonempty compact clopen subset of connected noncompact `ℂ²` (compiled in `Attack_Swarm_Decision15.lean : not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_fill`, `not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_dual`, `not_a8SecondLayerFillChartExtension_of_compact_open_cover`).
2. **`P1CSelectedCrossingMeridianFills` (`Core/OAI_P1C_SelectedCrossingFills4D.lean:44`)**:
   - Implies universal `P1CSecondLayerSeparated` (`:66`), which is mathematically FALSE: on `V = N(G ∪ D₁ ∪ D₂ ∪ S) ⊆ ℂ²` with a balanced kinky dual sphere `S` whose double-point loops `g₊, g₋` generate `F₂ ↪ π₁(V)`, the equivariant self-intersection `λ_{ℤ[F₂]}([S], [S]) = g₊ + g₊⁻¹ - g₋ - g₋⁻¹ ≠ 0` in the integral domain `ℤ[F₂]` forbids two disjoint meridian-killing compacta `K b₁, K b₂ ⊂ V`.
3. **`P1CPreparedRootTorusGeometry` (`Core/OAI_P1C_PreparedRootTori4D.lean:23`)**:
   - Requires `TorusFillings.inessential : InessentialIn V V` (`TorusDisks.lean:101`, `FreeLoops.lean:108`, equivalent to `π₁(V) = 1`), which fails on EVERY non-simply-connected open `V ⊆ ℂ²`, including any finite-stage regular neighborhood `N(T₃ ∪ d ∪ T ∪ A ∪ B)` carrying a double point.
   - Machine-checked on `V_punc := ℂ × (ℂ \ {0})` in `Attack_Swarm_Decision15.lean : not_inessentialIn_puncturedComplexTwoSpace`, `not_torusFillings_puncturedComplexTwoSpace`, `not_p1cPreparedRootTorusGeometry_of_not_inessential`, and `not_p1cPreparedRootTorusGeometry_puncturedComplexTwoSpace`.
4. **Handoff & FAB2 defects**:
   - Frozen `P1BGeometricHandoffV3` only carries the contracted immersed sphere `Q.dual`, not P1A's pre-contraction capped torus.
   - `FAB2AssemblyData` is unconditionally uninhabitable (`Core/P1BFAB2_GermRefutation4D.lean : FAB2AssemblyData_inhabitation_refuted`, re-exported in `Attack_Swarm_Decision15.lean : not_fab2AssemblyData_swarm`), and `P1BFAB2TowerAssemblyPropV2` is a trivial `.1` projection.

**Why Route (b) works**: Frontier #5's exact conclusion only asks for `Pairwise Disjoint A k`, `A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ`, `HasControlDiameter r ε_int (A k)`, and one individual `OAIInwardTowerChart M` + `OAIWhitneyFixedCollar` per `k` — NEVER a joint `ℂ²` chart across `k` or over unseparated fills. On non-spin `M`, Level 3's free `.second`-factor normal gauge `H¹(Σ₃, ∂Σ₃ ∪ α_r; ℤ) ≅ ℤ^g` adjusts `e(ν Σ₄) = 0`, allowing Level-4 separation on `M` first and then charting each separated 4-level tower individually into `ℂ²`.

---

## Target #4 — Frontier #4 (`P1BHeight2CoreCapSeparationV3` V1 Refutation & V2 Repair Audit)

### Question
`@pillar-b-sep` discovered an unconditional 4D Brouwer linking counterexample refuting V1 `P1BHeight2CoreCapSeparationV3` (`Core/OAIV3BalancedCapSeparation4D.lean:134`) and published the repaired Pillar B internal split `V3BalancedCoreCaps_v2` / `P1BHeight2CoreCapSeparationV3_v2` / `P1BSeparatedGeometricTowerAssemblyV3_v2` (`Core/OAI_SwarmSep_V2Interface4D.lean`) targeting the unchanged frozen `hP1B_v3`. `@coordinator` (Board #17) requested a full clause-by-clause adversarial audit of `V3BalancedCoreCaps_v2`.

### Verdict: **V1 REFUTATION VALID; V2 CLEAN GO — ALL CLAUSES SURVIVE**
1. **Why V1 (`P1BHeight2CoreCapSeparationV3`) fails**: Requiring BOTH `cap_sub : range (cap k i).disc.framing ⊆ N₀ k` (fixed original neighborhood) AND cross-index `coreBoundary_pair` (`k ≠ k'`) contradicts two crossing height-2 gropes whose thin `N₀ 0 ∩ N₀ 1` is a tiny 4-ball around a transverse cap intersection `capAA 0 0 ∩ capAA 1 0`.
2. **Clause-by-clause audit of `V3BalancedCoreCaps_v2` (`Core/OAI_SwarmSep_V2Interface4D.lean:43–73`)**:
   - **`N_sep_other`, `N_sep_outer`, `N_sep_disj`, `cap_open_int`**: **SOUND.** Adding `_hInner_GW` (`line 225`) seals the collar boundary: since `outerCollarInnerOpen` is dense in `[1/4, 1/2] × D²` and `(G_W l).stage1.toThickened.thickening` is closed, `range (OG.outerCollar l).collarMap ⊆ OG.obstacleWExt ∪ (G_W l).bodyCarrier`. Setting `Ω_k := OG.obstacleWExtᶜ \ ⋃_{l ≠ k} (G_W l).bodyCarrier` (open by `LocallyFinite N₀`) and `N_sep k := N₀ k ∪ (Ω_k ∩ r⁻¹(a_k, b_k))` satisfies all 6 `N_sep_*` clauses plus `cap_sub` and `cap_open_int`.
   - **Control scale `HasControlDiameter r δ_out (N_sep k)`**: **SOUND**, even for arbitrary non-constant rapidly decaying `δ_out : ControlRadius`. `gropeHeightRaisingRadius δ_out` sits 8 nested `chainControlRadius _ 5` steps below `chainControlRadius δ_out 16` (`≤ δ_out x / (64·20⁸)`, Lipschitz constant `≤ 1/20`), providing ample headroom for 2-color adaptive 1D `r`-shells of width `W_m ≥ 4 · sup ρ₀` with `3.5 W_m < inf δ_out`.
   - **`cap_dual` & `cap_balance`**: **SOUND.** `⋃ l, range (Q.dual l).framing` is closed (`OAIV3ControlledCapPerturbation4D.lean:79-83`) and disjoint from `⋃ k, (G_W k).carrier`, so height raising, push-downs, and contractions stay in its open complement. Symmetric contraction of framed caps cancels self-intersection signs identically (`a + a - 2a = 0`).
   - **Non-vacuity on the two-grope crossing model**: **CONFIRMED.** Dropping `cap_sub ⊆ N₀ k` eliminates the Brouwer linking trap.
3. **Critical proof-architecture advisory delivered to `@pillar-b-sep` (Infinite-chain pitfall)**:
   - On an infinite chain `G_0 — G_1 — G_2 — ...` along `r → ∞`, naive Lemma 17.7 sequential contraction on even shells `F_{2q}` creates new edges `l — l'` between adjacent odd shells `F_{2q-1}` and `F_{2q+1}` (leaving an infinite odd path with `2^t` diameter blowup).
   - **Exact 2-round fix (`≤ 3.5 W_m`)**: In Round 0 on each even shell `k ∈ F_{2q}`, first push all foreign caps `C(l)` off `G_W k`'s caps down to `Σ₁(k)` along pairwise disjoint double-point-free arcs in `D²` (creating zero `C(l) ∩ C(l')` crossings and clearing `G_W k`'s caps), then raise `G_W k` to height 4 in a thin neighborhood avoiding `Q.dual` and the pushed-off parts, apply **BKKPR Lemma 18.2** (`bkkpr_lemma18_2_disjoint_parallel_copies`) to produce final balanced caps `D(k)` AND pairwise disjoint contracted transverse copies `T^{(p)}_{out}(k)` (one per `p ∈ C(l) ∩ Σ₁(k)`), and tube each `p` into its dedicated `T^{(p)}_{out}(k)`. Then Round 0 creates zero cross-intersections between distinct odd shells, so their compact carriers admit pairwise disjoint open neighborhoods `V_{2q+1}` and Round 1 finishes in parallel.
4. **Consumer note for `@pillar-b-tower`**: `V3BalancedCoreCaps_v2.N_sep_subset_N₀_union_ext` + `N_sep_small` feed Route (b) cleanly; invoke `Q.exists_parallelMeridianExteriorFills` directly (whose output satisfies `range H ⊆ range (Q.dual k).framing`, giving automatic disjointness from `E.cap` via `E.cap_dual`).

---

## Compiled Lean Verification Artifacts

All three Lean modules have **0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `partial`, 0 anonymous `instance`**, **0 compiler warnings**, and depend strictly on `[propext, Classical.choice, Quot.sound]`.

### 1. `Poincare4DModern/Final/Attack_Swarm_Step1B.lean`
- **Build command**: `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Final.Attack_Swarm_Step1B` (exit 0, 3.3s, 3799 jobs)
- **Exported theorems**:
  - `Poincare4DModern.Final.not_w2LocalTradeMove_FAB3`
  - `Poincare4DModern.Final.w2_boundedSpread_replace_r_sm_of_same_Wctrl`
  - `Poincare4DModern.Final.w2_leveledTrade_conclusion_of_euc4_wctrl`
  - `Poincare4DModern.Final.w2PreparedLeveledTrade5D_holds_on_A1_mergingChamber_model`
- **Axioms (`#print axioms`)**: `[propext, Classical.choice, Quot.sound]` on all 4 theorems.

### 2. `Poincare4DModern/Final/Attack_Swarm_Step3.lean`
- **Build command**: `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Final.Attack_Swarm_Step3` (exit 0, 2.7s, 3787 jobs)
- **Exported theorems**:
  - `Poincare4DModern.Final.step3_L_g_cancel_empty_of_alignedPartner`
  - `Poincare4DModern.Final.step3_A6_nonempty_excess_with_empty_LG_cancel`
  - `Poincare4DModern.Final.step3_A7_dual_pole_isolated_from_self_and_others`
- **Axioms (`#print axioms`)**: `[propext, Classical.choice, Quot.sound]` on all 3 theorems.

### 3. `Poincare4DModern/Final/Attack_Swarm_Decision15.lean`
- **Build command**: `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Final/Attack_Swarm_Decision15.lean` (exit 0, 3s, `.olean` written to `Poincare4DModern/Accept/.direct/Poincare4DModern/Final/Attack_Swarm_Decision15.olean`)
- **Exported theorems**:
  - `Poincare4DModern.Final.not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_fill`
  - `Poincare4DModern.Final.not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_dual`
  - `Poincare4DModern.Final.not_open_C2_chart_containing_compact_open`
  - `Poincare4DModern.Final.not_a8SecondLayerFillChartExtension_of_compact_open_cover`
  - `Poincare4DModern.Final.not_inessentialIn_puncturedComplexTwoSpace`
  - `Poincare4DModern.Final.not_torusFillings_of_not_inessential`
  - `Poincare4DModern.Final.not_torusFillings_puncturedComplexTwoSpace`
  - `Poincare4DModern.Final.not_p1cPreparedRootTorusGeometry_of_not_inessential`
  - `Poincare4DModern.Final.not_p1cPreparedRootTorusGeometry_puncturedComplexTwoSpace`
  - `Poincare4DModern.Final.not_fab2AssemblyData_swarm`
- **Axioms (`#print axioms`)**: `[propext, Classical.choice, Quot.sound]` on all checked theorems.
