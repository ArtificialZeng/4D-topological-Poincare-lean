# TRUTH — LEAD-R17-H1-I4R24, T1: Independent Attack on the Three R24 Statements

Independent audit of the three R24 statements proposed in `lead_r17_h1_i4_stage2/source/I4TTwoStepStage2.lean`:
`I4T.I4Stage1ConnectedR24`, `I4T.I4Stage2ConnectedR24`, and `I4T.I4Stage2ConnectedHalfPrepLeaf`.

All compiled evidence below lives in official exit-0 modules in `source/` under namespace `Poincare4D.H1.Handle.I4U`:
- `source/I4UStage1R24.lean` (`build/I4UStage1R24-001.json`, exit 0)
- `source/I4UHalfCorePreserve.lean` (`build/I4UHalfCorePreserve-001.json`, exit 0)
- `source/I4UBandReflect.lean` (`build/I4UBandReflect-001.json`, exit 0)
- `source/I4UPairedSquareClass.lean` (`build/I4UPairedSquareClass-001.json`, exit 0)

---

## Statement 1: `I4T.I4Stage1ConnectedR24`

**Verdict: SURVIVES (PROVED unconditionally in T2 for every `R : OriginalRealization U`).**

### Checks performed
1. **Compatibility with all R23 post-conditions on every admissible input**:
   - The already-gated theorem `I4C.i4Stage1ArchFree_connectedFrontierSide` (`I4DArchFreeStage15`, line 100) unconditionally establishes every R23 post-condition (`IsClosed Y`, `Y ⊆ X`, `frontier Y ⊆ band R m b₁`, `Y \ band R m b₁ = X \ band R m b₁`, `InvUpTo 3 n Y`, `ComponentsMeetFrontier U (minusSide n) Y`, `FrontierComponentsMeetSide U (minusSide n) Y`, `I4ArchFree (minusSide n) Y`, `H2GenBound n r Y`, `{level b₁ ≤ f} ⊆ Y`, and `BandRelPi1From` preservation) **plus** `Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y))`.
   - When `X` has arbitrarily many frontier components far apart, `stage15_pick_band` chooses `b₁ ≥ h` *after* `X` using compactness of `frontier X` and `InvUpTo 3` path-joinedness so all joining paths lie inside `band R m b₁`.
   - When `X` has frontier components that do not meet `sideSet U (minusSide n)` at all, `stage15_run_interior` eliminates all of them (`isoCount` strictly decreases) using interior 1-handles connected to a side-meeting frontier component (supplied by `InvUpTo 3`'s `EndComponents` + `ComponentsMeetFrontier`), establishing `FrontierComponentsMeetSide`.
   - Then `stage15_run_half` merges all components of `frontierSide (minusSide n)` via `.half (minusSide n)` 1-handles inside `band R m b₁`, establishing `Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y))` while preserving `FrontierComponentsMeetSide`.
2. **Exact derivation of connected frontier from the actual Lean definitions**:
   - `FrontierComponentsMeetSide U s Y` is defined as `∀ x ∈ frontier Y, (connectedComponentIn (frontier Y) x ∩ (Y ∩ sideSet U s)).Nonempty`.
   - Because `connectedComponentIn (frontier Y) x ⊆ frontier Y`, any witness `w` lies in `frontier Y ∩ sideSet U s = frontierSide s Y` and in the same component of `frontier Y` as `x`.
   - Hence `ccMap (inclFrontierSide s Y) : ConnectedComponents (frontierSide s Y) → ConnectedComponents (frontier Y)` is surjective; with `Subsingleton (ConnectedComponents (frontierSide s Y))` this yields `Subsingleton (ConnectedComponents (frontier Y))` even when `frontier Y = ∅`.
   - Compiled in `I4U.subsingleton_connectedComponents_frontier_of_frontierSide` and **T2 gate root** `I4U.i4Stage1ConnectedR24_holds` (`source/I4UStage1R24.lean`, receipt `build/I4UStage1R24-001.json`).
3. **Non-vacuity**:
   - Compiled in `I4U.stage1ConnectedR24_removes_arch_on_archTail` (actual non-arch-free `archTail n Φ`) and `I4U.exists_anchored_r24_stage1_discharged` (ambient homotopy 4-sphere producer).

---

## Statement 2: `I4T.I4Stage2ConnectedR24`

**Verdict: SURVIVES (sound; connected frontier removes the prime-product obstruction; open doubts named below).**

### Checks performed
1. **Degenerate inputs**:
   - `r = 0`: `H2GenBound n 0 Y ↔ Subsingleton (H₂(Y, ∂⁻_n Y))` (`I4S.h2GenBound_zero_iff`), immediately closed by `I4S.stage2_zero_rank` (`L₂ = 0` or any padded `L₂`).
   - `b₂ ≤ m`: `band R m b₂ = ∅` (`I4S.band_eq_empty_of_upper_le`), forcing `frontier Y = ∅`, which contradicts `ComponentsMeetFrontier` (since `originalTail R b₁ ∩ sideSet U s` is nonempty by properness of `bottom`/`top` and compactness of `exhaustion b₁`); vacuous input.
   - `b₁ = b₂`: valid input with `BandRelPi1From (band R m b₂) (band R m b₂) Y` given directly.
   - Both signs (`n = 1` vs `n = 2`): symmetric in `minusSide n`.
2. **Prime-product cyclic rank-1 test (`H2GenBound n 1 Y`, order `p₁ ⋯ p_k`)**:
   - On a **disconnected** frontier `F₁ ⊔ ⋯ ⊔ F_k`, `I4T.exists_coprime_cyclic_rank_one` obstructed uniform `L₂` because any loop in `frontier Y` (or frontier-only disk boundary) is trapped in a single component `F_i`.
   - On a **connected** frontier (`Subsingleton (ConnectedComponents (frontier Y))`), `frontier Y` is locally path-connected (`frontier_locallyPathConnected NY`), hence **path-connected** (`PathConnectedSpace (frontier Y)`).
   - **Compiled evidence (`I4UPairedSquareClass`, receipt `build/I4UPairedSquareClass-001.json`)**:
     - `I4U.connected_frontier_class_has_frontier_loop`: on EVERY connected-frontier arch-free neat tail with a corner point `x₀`, EVERY class `g ∈ H₂(X, ∂⁻_n X; ℤ)` — including the single generator `(1, …, 1)` of `∏_{i=1}^k ℤ/pᵢℤ` for arbitrarily many primes `k` — lifts (via `I4T.frontier_to_minusBoundary_surjective_of_archFree` + degree-1 Hurewicz on path-connected `frontier X`) to a **SINGLE** frontier loop `γ : Path x₀ x₀` in `frontier X` with `[γ] = ∂ g` in `H₁(∂⁻_n X)` and `[γ] = 0` in `H₁(X)`.
     - `I4U.band_disk_of_paired_square` & `I4U.connected_frontier_class_has_band_paired_square_and_disk`: applying `I4S.frontier_loop_has_band_relative_square` produces a **SINGLE** paired square `H : I × I → X` staying inside `band R m b₂` (one frontier edge `γ`, one side edge `δ ⊆ X ∩ band R m b₂ ∩ sideSet U (minusSide n)`) and a **SINGLE** band-confined relative 2-disk `f : C(UnitDisk, X)` staying inside `band R m b₂` whose relative homology class is **EXACTLY `g`**.
   - Therefore, for `H2GenBound n 1 Y` of arbitrary cyclic order `p₁ ⋯ p_k`, `2 · 1 = 2` steps (1 `.half (minusSide n)` 1-handle along a smoothed perturbation of `δ` + 1 `.interior` 2-handle along the resulting frontier-only disk) suffice geometrically regardless of `k`. The connected frontier genuinely removes `exists_coprime_cyclic_rank_one`.
3. **Open doubts named honestly (do not round up to "proved")**:
   - **Inductive invariant for `r ≥ 2` inside fixed `band R m b₂`**: as shown under Statement 3 below, `Stage2BandState` (which demands `BandRelPi1From (band R m b₁') (band R m b₂)` with `frontier ⊆ band R m b₁'`) CANNOT be maintained across `r ≥ 2` steps when moves enter `band R m b₂ \ band R m b₁`. Proving `I4Stage2ConnectedR24` for `r ≥ 2` requires inducting on a weaker frontier-only relative-`π₁` invariant in `band R m b₂` (every frontier path straightens to `V_s` inside `Y ∩ band R m b₂`), NOT `Stage2BandState`.
   - **Unproved Step-1 geometry**: perturbing the side loop `δ` to a smooth `.half (minusSide n)` 1-handle core in `X ∩ band R m b₂ ∩ sideSet U (minusSide n)` whose homotopy class matches `δ` (note `H1I2.arcSiteLeaf_holds` currently forgets the homotopy class of `A.path`), retracting `H` onto `Res.tail ∩ band R m b₂` with boundary in `frontier Res.tail`, and collar-pushing `f` into `interiorStratum U`.

---

## Statement 3: `I4T.I4Stage2ConnectedHalfPrepLeaf`

**Verdict: SURVIVES WITH COMPILED STRUCTURAL OBSTRUCTION (SUSPICIOUS / OBSTRUCTED NEAR THE TOP OF `band R m b₂`; repair recommended under Rule 3.5).**

### Checks that PASS (compiled)
1. **`g = 0` and empty batch `j = 0`**:
   - Compiled in `I4U.half_prep_holds_at_zero_of_interior_frontier` (`I4UHalfCorePreserve`, receipt `build/I4UHalfCorePreserve-001.json`): at `g = 0`, `j = 0` and `O = ∅` satisfy every clause of `I4Stage2ConnectedHalfPrepLeaf` whenever `(frontier X ∩ interiorStratum U).Nonempty` (forced whenever `frontier X ≠ ∅`, which `ComponentsMeetFrontier` enforces on every tail).
2. **Preservation of `ConnectedStage2Core` and `I4ArchFree` for `∀ Res` under single `.half` 1-handles (`j = 1`)**:
   - Compiled in `I4U.subsingleton_frontierSide_of_single_half_one` and `I4U.connectedStage2Core_and_archFree_of_single_half_one` (`I4UHalfCorePreserve`, receipt `build/I4UHalfCorePreserve-001.json`): for ANY single `.half (minusSide n)` 1-handle (`j = 1, k = 1, O ⊆ band R m b₂`) and EVERY `Res : HandleResultR2 X N .subtract S O`:
     - `Subsingleton (ConnectedComponents (frontierSide (minusSide n) Res.tail))` is preserved (from `I4C.frontierSide_pi0_equiv_half_coreUnion`),
     - `I4ArchFree (minusSide n) Res.tail` is preserved (any map from a `Subsingleton` is injective),
     - `FrontierComponentsMeetSide` is preserved (`I4C.frontierComponentsMeetSide_of_single_half_one`),
     - `Subsingleton (ConnectedComponents (frontier Res.tail))` is preserved,
     - `InvUpTo 3` (`I4C.invUpTo_three_of_single_half_one_subtract`) and `ComponentsMeetFrontier` (`I4C.componentsMeetFrontier_of_nonempty_frontierSide`) are preserved.
   - Note: for `j ≥ 2`, frozen `HandleResultR2` lacks pairwise disjoint cocores, so `j ≥ 2` cannot establish `InvUpTo 3` via the existing single-move supplier (`I4SingleMovePreservesInv3` is `j = 1` only).
3. **`halfSubtractH2Equiv` transport**:
   - Checked against `I4THalfHandleH2.lean` and `I4TTwoStepStage2.lean`: `halfSubtractH2Equiv = j_*⁻¹ ∘ q_*` is an exact `ℤ`-linear isomorphism `H₂(X, ∂⁻_n X) ≃ₗ[ℤ] H₂(Res.tail, ∂⁻_n Res.tail)` and preserves `H2GenBound n r` with zero rank inflation. No flaw in `halfSubtractH2Equiv`.

### Compiled Structural Obstruction: the top-of-band `b₁ ≤ b₂` trap
Look at lines 214–217 of `I4TTwoStepStage2.lean`: `I4Stage2ConnectedHalfPrepLeaf` requires `∃ b₁ ≤ b₂` satisfying simultaneously:
- (a) `frontier Res.tail ⊆ band R m b₁`,
- (b) `originalTail R b₁ ⊆ Res.tail`,
- (c) `BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Res.tail`, and
- (d) `∀ z, (f z).val ∈ band R m b₁ ∩ interiorStratum U`.

This creates an obstruction whenever a class `g` (whether ALREADY in `NullFrontierSubmodule n X` or outside it!) lives near the top of `band R m b₂` (i.e. its paired square `H` and side loop `δ` from `BandRelPi1From (band R m b₁₀) (band R m b₂) X` enter `band R m b₂ \ band R m b₁₀` with `b₂ = b₁₀ + 1`):
1. **Compiled forcing of `b₁ = b₂`** (`I4UHalfCorePreserve`, receipt `build/I4UHalfCorePreserve-001.json`):
   - `I4U.b1_eq_b2_of_core_above_prev`: if `b₂ ≤ k + 1` and ANY handle core `(S i).disk` contains a point `w` with `R.inputs.level k ≤ R.function w`, then `originalTail R b₁ ⊆ Res.tail` + `Res.core_done i` (`Disjoint (S i).disk Res.tail`) **FORCES `b₁ = b₂`**.
   - `I4U.b1_eq_b2_of_disk_above_prev`: if `b₂ ≤ k + 1` and the filling disk `f` contains a point `(f z₀).val` with `R.inputs.level k ≤ R.function (f z₀).val`, then `∀ z, (f z).val ∈ band R m b₁` **FORCES `b₁ = b₂`**.
2. **Compiled reflection of `BandRelPi1From B₂ B₂`** (`I4UBandReflect`, receipt `build/I4UBandReflect-001.json`):
   - `I4U.bandRelPi1From_self_of_single_half_one`: for ANY single `.half s` `k = 1` handle with `frontier X ⊆ B₂` and `closure O ⊆ B₂`, and ANY `Res : HandleResultR2 X N .subtract S O`:
     `BandRelPi1From s B₂ B₂ Res.tail → BandRelPi1From s B₂ B₂ X`!
     (For `j = 0, O = ∅`, `Res.tail = X`, so the implication is identity.)
3. **Obstruction consequence**:
   - On any input `X` with `Stage2BandState R m n b₂ X` witnessed by `b₁₀ < b₂` (e.g. `b₂ = b₁₀ + 1`), `BandRelPi1From (band R m b₁₀) (band R m b₂) X` holds, while **`BandRelPi1From (band R m b₂) (band R m b₂) X` is NOT supplied** and is false for general Morse realizations `R` with relative-`π₁` topology in `{level b₁₀ ≤ f < level b₂}`.
   - Yet any class `g` whose `.half` 1-handle core or prepared disk `f` enters `{level b₁₀ ≤ f < level b₂}` forces `b₁ = b₂`, and therefore forces `BandRelPi1From (band R m b₂) (band R m b₂) X` (for all `j ≤ 1` with `closure O ⊆ band R m b₂`).
   - Thus `I4Stage2ConnectedHalfPrepLeaf` cannot be proved via `I4SPairedSquare` (whose square lives in `band R m b₂`, not `band R m b₁₀`) without removing the artificial `∃ b₁ ≤ b₂` + `BandRelPi1From (band R m b₁) (band R m b₂)` clause from the post-condition.
4. **Why verdict is SURVIVES-WITH-OBSTRUCTION rather than REFUTED**:
   - By rules 3.1/3.6, `REFUTED` requires a compiled proof `¬ I4Stage2ConnectedHalfPrepLeaf R` on an actual `R : OriginalRealization U`. On the standard radial Morse function on `ℝ⁴ × [0, 1]`, `{level b₁₀ ≤ f < level b₂}` is a simply-connected product shell `S³ × [r₁, r₂) × [0, 1]`, so `BandRelPi1From (band R m b₂) (band R m b₂)` does not fail on radial `R`; a literal refutation requires building a concrete non-radial `OriginalRealization` with nontrivial relative `π₁` in a band slice plus a homological lower bound on every disk for `g`.
   - Accordingly, we report `I4Stage2ConnectedHalfPrepLeaf` honestly as **SURVIVES WITH COMPILED STRUCTURAL OBSTRUCTION**, keep the frozen T3 gate root `I4U.i4GeometryWR22_of_half_prep_leaf` on the exact frozen R24 statement, and additionally investigate/construct an obstruction-free Rule 3.5 revision (`I4Stage2ConnectedHalfPrepLeafR2`) replacing `Stage2BandState` by a frontier-only relative-`π₁` invariant in `band R m b₂`.


---

## Addendum — Compiled Rule 3.5 Repair & T4 Geometric Reduction

After T1–T3, we built an obstruction-free Rule 3.5 fixed-band repair and completed the homological/topological half of T4 across 9 additional official exit-0 modules (13 modules total in `source/`, ALL ≤ 298 lines, zero warnings, zero forbidden tokens, all 22 headline theorems verified under `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]` in `dev/probe/AuditI4U.lean`, run `053-AuditI4U`, exit 0):

1. **Fixed-band invariant (`I4U.FrontierRelPi1InBand`, `I4U.Stage2FixedBandState`)**:
   - Replaces `Stage2BandState` (and its `b₁ ≤ b₂` trap) with `FrontierRelPi1InBand (minusSide n) (band R m b₂) Y`: `frontier Y ⊆ band R m b₂` and every path in `Y ∩ band R m b₂` staying in `frontier Y` between points of `sideSet U (minusSide n)` straightens inside `Y ∩ band R m b₂` into `Y ∩ band R m b₂ ∩ sideSet U (minusSide n)`.
   - Implied by R24 Stage 2 input (`I4U.frontierRelPi1InBand_of_bandRelPi1From`, `I4UFrontierRelPi1`).
   - Preserved by EVERY single `.interior` `k = 2` subtraction with `closure O ⊆ band R m b₂ ∩ interiorStratum U` (`I4U.frontierRelPi1InBand_of_single_interior_two`, `I4UFrontierRelPi1`, via unconditional `I4U.disk2_attachment_lifts_paths` in `I4UDisk2Lift`).
   - Preserved by EVERY single `.half (minusSide n)` `k = 1` subtraction with `closure O ⊆ band R m b₂` (`I4U.frontierRelPi1InBand_of_single_half_one`, `I4UFrontierRelPi1Half`, via pure structural-recursion `I4U.disk1_attachment_straightens_paths` in `I4UDisk1Straighten`).
2. **Repaired Step-1 leaf (`I4U.I4Stage2ConnectedHalfPrepLeafR2`)**:
   - Eliminates the `b₁ = b₂` forcing trap and restricts to `g ≠ 0` (avoiding empty-frontier edge cases), while compiling Step 2 cleanly to the **EXACT frozen `I4T.I4Stage2ConnectedR24 R`** (`I4U.i4Stage2ConnectedR24_of_half_prep_leaf_R2`, `I4U.i4GeometryWR22_of_half_prep_leaf_R2`, and Rule 3.5(a) non-vacuity `I4U.exists_anchored_r24_half_prep_R2` in `I4UHalfPrepR2`, receipt `build/I4UHalfPrepR2-001.json`).
3. **Full T4 reduction to ONE minimal 4-manifold smoothing leaf (`I4U.I4HomotopicHalfArcLeaf R`)**:
   - Discharged unconditionally: interior-stratum push of any frontier-only disk (`I4U.frontier_disk_push_into_interiorStratum`, `I4UInteriorDiskPush`), soup-can retraction of any `B₂`-confined core-boundary disk onto a frontier-only disk in `B₂ ∩ interiorStratum U` preserving `halfSubtractH2Equiv` (`I4U.half_retract_disk_to_interior_frontier`, `I4UHalfPrepRetract`), core & `I4ArchFree` preservation (`I4UHalfCorePreserve`), fixed-band `FrontierRelPi1InBand` preservation (`I4UFrontierRelPi1Half`), and non-emptiness of `frontierSide` for `g ≠ 0` (`I4U.nonempty_frontierSide_of_ne_zero`, `I4UHomotopicHalfArc`).
   - `I4U.i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc`, `I4U.i4GeometryWR22_of_homotopic_half_arc`, and `I4U.exists_anchored_r24_homotopic_half_arc` (`I4UHomotopicHalfArc`, receipt `build/I4UHomotopicHalfArc-001.json`) reduce BOTH `I4Stage2ConnectedHalfPrepLeafR2 R` and frozen `I4C.i4GeometryWR22 R` to `I4U.I4HomotopicHalfArcLeaf R` (homotopically approximating a side loop `δ ⊆ X ∩ band R m b₂ ∩ sideSet U (minusSide n)` based at `x₀ ∈ frontierSide` by a loop in `frontier X ∪ (S 0).disk` for ONE `.half (minusSide n)` 1-handle site `(S, O)` with `closure O ⊆ band R m b₂`).
