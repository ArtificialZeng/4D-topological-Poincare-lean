# HANDOFF — LEAD-R17-H1-I4S2 (Session 1 + Continuation 2)

- **Overall Status**: **REDUCED** (NOT `CLOSED`).
- **Frozen Target (`I4C.I4Stage2ArchFreeR23 R`)**: NOT proved unconditionally (`I4T.i4Stage2ArchFreeR23_holds` is **NOT BUILT**).
- **Open leaves (frozen I4 `i4GeometryWR22 R`)**: **2 → 2** (`I4Stage1ArchFree R` unchanged; `I4Stage2ArchFreeR23 R` reduced from single-step `I4Stage2ControlledGeneratorStep R` / `I4Stage2RankDropStep R` — both obstructed — to the strictly weaker two-step `I4T.I4Stage2TwoStepRankDrop R`; alternatively under the proposed R24 split, 2 open leaves: `I4Stage1ConnectedR24 R` + Step-1-only `I4Stage2ConnectedHalfPrepLeaf R`, since `I4BandRelPi1Leaf R` is already proved unconditionally as `I4S.i4BandRelPi1Leaf_holds`).
- **Scope Hygiene**: `source/` contains **11** modules (3 unmodified from Session 1 + 8 new from Continuation 2), ALL ≤ 300 lines, ALL matching exit-0 receipts in `build/`, zero forbidden tokens, and all headline theorems verified under `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]` (`dev/probe/AuditCont2.lean`, run `046-AuditCont2`, exit 0). Session 1's unbuilt `source/I4TClassKill.lean` was moved to `dev/I4TClassKill.lean`.

---

## 1. Module & Receipt Inventory (`source/`, exit-0 receipts only)

| Module | Author | Lines | Official Receipt | Exit | Role |
|---|---|---:|---|---:|---|
| `I4TRouteEvidence` | Session 1 | 172 | `build/I4TRouteEvidence-001.json` | 0 | `i4AllowedR22_*`, `exists_spanning_avoiding`, `controlled_step_forces_top` |
| `I4TRankStep` | Session 1 | 123 | `build/I4TRankStep-001.json` | 0 | `I4Stage2RankDropStep`, reduction to frozen target (`L₂ = r`), conditional non-vacuity |
| `I4TConnecting` | Session 1 | 108 | `build/I4TConnecting-001.json` | 0 | `range_frontier_eq_ker`, conditional `controlled_step_forces_connecting_zero` |
| `I4TTruthCore` | Cont. 2 | 300 | `build/I4TTruthCore-001.json` | 0 | `no_mixed_handleSiteR2`, unconditional `interiorKillable_connecting_eq_zero`, `h1_corner_surj_side` |
| `I4TArchConnecting` | Cont. 2 | 289 | `build/I4TArchConnecting-001.json` | 0 | `frontier_to_minusBoundary_surjective_of_archFree`, `minusConnecting_eq_zero_of_stage2_state` |
| `I4TDiskAttachH2` | Cont. 2 | 294 | `build/I4TDiskAttachH2-002.json` | 0 | `disk1_relativeH2_subsingleton`, `diskAttachment_relativeH2_bijective` |
| `I4TFiniteDiskSpan` | Cont. 2 | 274 | `build/I4TFiniteDiskSpan-001.json` | 0 | `NullFrontierSubmodule`, `site_non_half_disk_props`, `finite_disk_union_mem_nullFrontier` |
| `I4TBatchKernel` | Cont. 2 | 250 | `build/I4TBatchKernel-001.json` | 0 | Universal single-batch kernel theorem `any_batch_kill_mem_nullFrontier` |
| `I4TResidueAttack` | Cont. 2 | 299 | `build/I4TResidueAttack-001.json` | 0 | Attack on `I4TRankStep` & `I4S` residue, disconnected-frontier obstructions, producer audit |
| `I4THalfHandleH2` | Cont. 2 | 258 | `build/I4THalfHandleH2-001.json` | 0 | `half_subtract_trace_bijective`, `halfSubtractH2Equiv`, `half_subtract_kills_only_zero`, `h2GenBound_iff_of_half_subtract` |
| `I4TTwoStepStage2` | Cont. 2 | 296 | `build/I4TTwoStepStage2-001.json` | 0 | Frozen two-step reduction `I4Stage2TwoStepRankDrop` + R24 connected split & Step 2 compilation |

Namespace for all modules: `Poincare4D.H1.Handle.I4T`.

---

## 2. Classification of Results (Rule 3.6)

### REFUTED (Session 1's two route-deciding claims)
1. **Claim (b) — "`.mixed` half-disk two-handles open Route B"** (`I4TRouteEvidence`, Session 1 `TRUTH.md`):
   - **REFUTED** by `I4T.no_mixed_handleSiteR2` & `I4T.handleSiteR2_placement_cases` (`I4TTruthCore`, receipt `I4TTruthCore-001.json`, from accepted `I3C.mixed_handleSiteR2_impossible`). Although `i4AllowedR22 .subtract (.mixed s) 2` holds, **no `.mixed s` `HandleSiteR2` exists at all**. Route B via `.mixed` two-handles is permanently closed under frozen `HandleSiteR2`.
2. **Claim (a) — "`∂ ≠ 0` is possible on an admissible arch-free tail"** (Session 1 `TRUTH.md` lines 43–60):
   - **REFUTED** by `I4T.h1_corner_surj_side` (`I4TTruthCore`), `I4T.frontier_to_minusBoundary_surjective_of_archFree`, `I4T.minusConnecting_eq_zero_of_archFree`, and `I4T.minusConnecting_eq_zero_of_stage2_state` (`I4TArchConnecting`, receipt `I4TArchConnecting-001.json`). Because both sides `V_s` of every `OriginalRealization U` are contractible (`H₁(V_s) = 0`), `H₁(Fr X ∩ V_s) ↠ H₁(X ∩ V_s)`, so `H₂(X, Fr X) ↠ H₂(X, ∂⁻_n X)` and **`minusConnecting n X = 0` unconditionally** on every closed neat compact-complement arch-free tail (even without `InvUpTo 3`). Session 1's refutation schema `I4TConnecting.not_controlled_step_of_connecting_ne_zero` is **vacuous** on every arch-free tail.

### PROVED (unconditional theorems, standard axioms only)
1. **Unconditional completion of Session 1's `hKill` premise**:
   - `I4T.interior_kill_mem_range_frontier`, `I4T.interiorKillable_connecting_eq_zero`, `I4T.controlled_step_forces_connecting_zero_uncond` (`I4TTruthCore`).
2. **Universal single-batch kernel obstruction (attacks ALL single-step residues regardless of `j, k`, placement)**:
   - `I4T.disk1_relativeH2_subsingleton`, `I4T.diskAttachment_relativeH2_bijective` (`I4TDiskAttachH2`).
   - `I4T.NullFrontierSubmodule`, `I4T.finite_disk_union_mem_nullFrontier` (`I4TFiniteDiskSpan`).
   - `I4T.any_batch_kill_mem_nullFrontier` (`I4TBatchKernel`): for ANY closed neat `X`, ANY `j`, ANY pairwise-disjoint subtraction batch `S : Fin j → HandleSiteR2 X N .subtract` (any `k ∈ {1, 2}`, any placement), and ANY `Res` with compact `frontier Res.tail`, `ker(H₂(X, ∂⁻_n X) → H₂(X, traceMinus n X Res.tail)) ≤ NullFrontierSubmodule n X`.
   - `I4T.rank_drop_step_forces_nullFrontier_top_of_rank_one` & `I4T.not_rankDropStep_of_nonNull_rankOne` (`I4TResidueAttack`): Session 1's `I4T.I4Stage2RankDropStep R` forces `NullFrontierSubmodule n X = ⊤` on EVERY rank-1 admissible tail `X`.
   - `I4T.controlled_step_forces_nullFrontier_top` & `I4T.not_controlled_step_of_nonNull` (`I4TResidueAttack`): `I4S.I4Stage2ControlledGeneratorStep R` forces `NullFrontierSubmodule n X = ⊤` on EVERY admissible tail (any rank).
3. **Exact `H₂` invariance under `.half (minusSide n)` subtractions**:
   - `I4T.half_subtract_trace_relHomology_subsingleton`, `I4T.half_subtract_trace_bijective`, `I4T.halfSubtractH2Equiv`, `I4T.half_subtract_kills_only_zero`, `I4T.h2GenBound_iff_of_half_subtract` (`I4THalfHandleH2`): every `.half (minusSide n)` subtraction batch (any `j`, any `k ∈ {1, 2}`) induces an isomorphism `H₂(X, ∂⁻_n X) ≃ₗ[ℤ] H₂(Res.tail, ∂⁻_n Res.tail)`, kills ONLY `0`, and preserves `H2GenBound n r` exactly.
4. **Disconnected-frontier obstructions (topological + algebraic)**:
   - `I4T.clopen_frontier_disk_mem_one_side` & `I4T.z2_avoids_both_axes` (`I4TResidueAttack`): every continuous disk `(D², S¹) → (X, F₁ ⊔ F₂)` lands in one clopen piece; `{(1,1), (1,2)}` spans `ℤ × ℤ` avoiding both axes.
   - `I4T.exists_coprime_cyclic_rank_one` (`I4TResidueAttack`): for every `L : ℕ`, `L + 1` distinct primes give a rank-1 cyclic module `∏_{i : Fin (L+1)} ℤ/pᵢℤ` for which killing any `≤ L` factors leaves a nonzero quotient (exact algebraic obstruction to uniform-length `L₂` single-component proofs of frozen `I4C.I4Stage2ArchFreeR23 R`).
5. **Connected-frontier preservation & non-vacuity**:
   - `I4T.connected_frontier_of_interior_subtract` (`I4TTwoStepStage2`): any subtraction with `closure O ⊆ interiorStratum U` preserves `Subsingleton (ConnectedComponents (frontier Y))` under `I4ArchFree` + `FrontierComponentsMeetSide`.
   - `I4T.rankDropStep_input_producers` (`I4TResidueAttack`) and `I4T.exists_anchored_r24_realization` (`I4TTwoStepStage2`).

### REDUCED (with explicit remaining hypotheses & producers)
1. **Session 1 single-step reduction (OBSTRUCTED — do NOT pursue)**:
   - `I4TRankStep.i4Stage2ArchFreeR23_of_rank_drop_step`: `I4Stage2RankDropStep R → I4C.I4Stage2ArchFreeR23 R` (`L₂ = r`).
   - `I4TRankStep.i4GeometryWR22_of_stage1_and_rank_drop_step`: `I4Stage2RankDropStep R → I4Stage1ArchFree R → i4GeometryWR22 R`.
   - **Verdict**: SURVIVES-WITH-COMPILED-OBSTRUCTION (forces `NullFrontierSubmodule n X = ⊤` on every rank-1 admissible tail; not formally refuted only because a smooth neat `OriginalRealization` commutator counter-tail was not built).
2. **Continuation 2 two-step reduction of EXACT FROZEN `I4C.I4Stage2ArchFreeR23 R`**:
   - `I4TTwoStepStage2.i4Stage2ArchFreeR23_of_two_step_rank_drop`: `I4Stage2TwoStepRankDrop R → I4C.I4Stage2ArchFreeR23 R` (`L₂ = 2 * r`).
   - `I4TTwoStepStage2.two_step_rank_drop_of_rank_drop_step`: strictly weaker than `I4Stage2RankDropStep R`.
   - `I4TTwoStepStage2.i4GeometryWR22_of_stage1_and_two_step_rank_drop`: conditional T3 assembly.
   - **Why it defeats the single-batch obstruction**: Step 1 (`.half (minusSide n)` 1-handle along a straightened side loop `τ` from `I4SPairedSquare`) preserves `H₂(X, ∂⁻X)` isomorphically (`halfSubtractH2Equiv`) while enlarging `frontier Y₁` and `NullFrontierSubmodule n Y₁`, so Step 2 (`.interior` 2-handle) can kill classes outside `NullFrontierSubmodule n X`.
   - **Remaining obstruction on disconnected frontiers**: still inherits `I4C.I4Stage2ArchFreeR23`'s `∃ L₂` before `∀ Y` against `exists_coprime_cyclic_rank_one`.
3. **Continuation 2 proposed R24 connected-frontier split (Rule 3.5 — bypasses ALL obstructions)**:
   - `I4TTwoStepStage2.i4GeometryWR22_of_stage1_stage2_R24`: `I4Stage1ConnectedR24 R → I4Stage2ConnectedR24 R → i4GeometryWR22 R` (rule 3.5(b) re-proved assembly with `I4S.i4BandRelPi1Leaf_holds R` substituted; rule 3.5(a) non-vacuity in `exists_anchored_r24_realization`).
   - `I4TTwoStepStage2.i4Stage2ConnectedR24_of_half_prep_leaf`: **Step 2 is compiled completely** (`.interior` 2-handle kill via `I4SSiteKill.single_interior_site_kills_filling_class` + `h2GenBound_drop_of_single_interior_kill` + `invUpTo_three_of_single_interior_subtract` + `archFree_of_single_interior_two` + `bandRelPi1From_after_single_interior` + `connected_frontier_of_interior_subtract`), reducing `I4Stage2ConnectedR24 R` (`L₂ = 2 * r`) to **Step 1 ONLY**: `I4T.I4Stage2ConnectedHalfPrepLeaf R` (one `.half (minusSide n)` 1-handle batch placing ONE class `g` into a source-band frontier-only 2-disk).

### NOT BUILT
- `I4T.i4Stage2ArchFreeR23_holds` (unconditional T2 — blocked by commutator obstruction on single-step routes and disconnected-frontier prime-product obstruction on uniform `L₂` single-component routes).
- `I4T.i4GeometryWR22_of_stage1` (unconditional T3 — depends on T2).
- `dev/I4TClassKill.lean` (Session 1 unbuilt file moved out of `source/`; strictly stronger than `I4TRankStep` and obstructed by `any_batch_kill_mem_nullFrontier`).
- Literal smooth neat `OriginalRealization U` counter-tail with `NullFrontierSubmodule n X ≠ ⊤` (left unbuilt; hence `I4Stage2RankDropStep` and `I4Stage2ControlledGeneratorStep` are formally classified SURVIVES-WITH-COMPILED-OBSTRUCTION, not REFUTED).

---

## 3. Non-Vacuity & Producer Table (Rule 3.1 / 3.5)

| Input / Hypothesis | Producer | Status |
|---|---|---|
| `R : OriginalRealization U` + `stagesMeetFrontier R` | `I4C.exists_anchored_r23_realization` / `I4T.exists_anchored_r24_realization` | **PROVED** (unconditional on any homotopy 4-sphere) |
| `I4BandRelPi1Leaf R` | `I4S.i4BandRelPi1Leaf_holds` | **PROVED** (R16, unconditional) |
| `H2GenBound n r Y` | `I4C.i4FiniteGenH2_holds` | **PROVED** (R16, unconditional) |
| `i2GeometryW R` | `H1I2.R16.i2GeometryW_holds` | **PROVED** (R16, unconditional) |
| `i3GeometryW R` | I3 lane | **OPEN** (upstream) |
| `Stage2State R m n b₂ r Y` (input to `I4TRankStep` & `I4Stage2TwoStepRankDrop`) | `I4T.stage2State_inhabited_conditional` via `I4S.actual_anchored_stage2_input` | **CONDITIONAL** on open `i3GeometryW` + `I4Stage1ArchFree` |
| `I4Stage1ArchFree R` (frozen) / `I4Stage1ConnectedR24 R` (proposed R24) | I4 Stage 1 lane | **OPEN** (connecting finitely many frontier components in Stage 1 via `.half` 1-handles needs no uniform `L₁` before `∀ X`) |
| `I4Stage2ConnectedHalfPrepLeaf R` (proposed R24 Stage 2 Step 1) | Next Stage 2 geometric lane | **OPEN** (needs `I4SPairedSquare` + `.half` 1-handle surgery along straightened side loop + `I4CSoupCan` disk projection + `I4SingleMovePreservesInv3` for `.half` `k = 1`) |

---

## 4. Lead Decisions Needed for R24

1. **Adopt the R24 connected-frontier Stage 1 / Stage 2 split (`I4Stage1ConnectedR24` + `I4Stage2ConnectedR24`)**?
   - Recommended: **YES**. `I4Stage1ArchFree` is already open and chooses `L₁` *after* `∀ X`, so connecting the finite number of frontier components of `X` by `.half (minusSide n)` 1-handles (which preserve `H₂` isomorphically by `I4T.halfSubtractH2Equiv`) fits naturally in Stage 1 and eliminates the `exists_coprime_cyclic_rank_one` uniform-`L₂` obstruction in Stage 2 without modifying frozen `HandleResultR2`.
   - Alternative (if keeping disconnected frontiers in Stage 2): add `Pairwise Disjoint (Res.cocore i).set` to `HandleResultR2` so multi-handle batches (`j ≥ 2`) can preserve `InvUpTo 3` simultaneously across unboundedly many components.
2. **Next geometric leaf to dispatch for Stage 2**:
   - Do **NOT** dispatch any `.mixed` route or single-step (`L₂ = r`) residue.
   - Dispatch **Step 1 only (`I4T.I4Stage2ConnectedHalfPrepLeaf R`)** together with closing the `.half` `k = 1` half of `I4C.I4SingleMovePreservesInv3 R` (whose soup-can retract `I4CSoupCan.half_cocore_strong_retract` + `simplyConnectedSpace_sphere_disk3` and Van Kampen `I4CDiskReflect.pi1_open_left_bijective` are already compiled). Step 2 is already compiled in `source/I4TTwoStepStage2.lean`.
