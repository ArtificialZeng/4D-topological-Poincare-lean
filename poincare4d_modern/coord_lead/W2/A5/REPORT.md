STATUS: CLOSED

# W2-A5 — Helper Lane Report (Original + Continuations 1, 2, and 3)

## Overview of Closed Deliverables

| Phase | Target | Acceptance Theorem | Status | Gate / Axioms |
| :--- | :--- | :--- | :--- | :--- |
| Original | Step 2 simultaneous shrink slab-control transfer + full V2 reduction over single slide | `Poincare4DModern.Accept.a5_closed` (`Accept/A5.lean`) | **CLOSED** | Lead gate PASSED; `[propext, Classical.choice, Quot.sound]` |
| Continuation 1 | Hostile audit of single slide + 5D single framed neck slide proof + concrete Euclidean `_nonvacuous` witness | `exists_single_annular_handle_slide_upperHalf_A5_5d`, `step2_single_annular_handle_slide_upperHalf_A5_nonvacuous` | **CLOSED** | Lead gate PASSED (177 modules); `[propext, Classical.choice, Quot.sound]` |
| Continuation 2, Part 1 | Decision 11 unique `Zero ClosedD2` naming + unconditional Step 2 V2 closure in one environment | `Poincare4DModern.Accept.a5c_closed : BKKPR20Step2Obligation5D_v2` (`Accept/A5c.lean`) | **CLOSED** | Lead Decision 12 gate PASSED (closure 102,660 constants; zero hypotheses); `[propext, Classical.choice, Quot.sound]` |
| Continuation 2, Part 2 | Decision 13 Step 1B local moves (1) multi-core same-height swap tube & (2) single saddle critical point (`1 ≤ k ≤ 4`) to exact height `k` | `Poincare4DModern.Accept.a5d_closed : W2SingleCritToExactLevel5D_A5` (`Accept/A5d.lean`) | **CLOSED** | Lead gate PASSED (14:21Z, 160 modules, 99,190 constants); `[propext, Classical.choice, Quot.sound]` |
| Continuation 3 | Decision 14 / 14a Step 1B exact same-level theorem (`W2WallTrappedSameLevel5D_A1`) + Decision 8/9 concrete off-level Euclidean non-vacuity witness | `Poincare4DModern.Accept.a5e_closed : W2WallTrappedSameLevel5D_A1` (`Accept/A5e.lean`), `w2_wallTrapped_sameLevel_A5_nonvacuous` | **CLOSED** | Ready for gate (3782 / 3783 jobs, 0 warnings); `[propext, Classical.choice, Quot.sound]` |

---

## Continuation 3 — Step 1B Same-Level Theorem (`Accept/A5e.lean`) & Off-Level Non-Vacuity (Decisions 14 / 14a)

Per LEAD Decisions 14 & 14a (`2026-12-05T14:16Z`–`14:18Z`), A5 owns the full wall-trapped same-level rearrangement theorem targeting the canonical Decision 14a statement `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1` (defined in `Poincare4DModern/Outer/BKKPR20_Step1_A1_SameLevelStatement5D.lean`, already imported by S1B's gated consumer `BKKPR20_Step1_W2TradeConsumer5D.lean` and `Accept/S1B.lean`), while retaining the standalone `BKKPR20_Step1_A5_SameLevelStatement5D.lean` compiled before Decision 14a with a one-line definitional bridge.

### Exact Statements

#### 1. Standalone Statement (`Poincare4DModern/Outer/BKKPR20_Step1_A5_SameLevelStatement5D.lean`)
SHA-256: `f259ea08d8417332cc58ec709b02eb2178c685735b283cbb02444780ed3ed0b5`
- Defines `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A5` (verbatim 13:54Z statement, definitionally identical to `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1`).

#### 2. Global Locally Finite Iteration & Acceptance (`BKKPR20_Step1_A5_SameLevelClosure5D.lean`, `Accept/A5e.lean`)
SHA-256:
- `Poincare4DModern/Outer/BKKPR20_Step1_A5_SameLevelClosure5D.lean`: `e2c6139f2a5509e6b1480520b68ef0eea92c27e86c5507bbc9a045f527edcf00`
- `Poincare4DModern/Accept/A5e.lean`: `53c3d797e5ae37758945fbc1daafce172acba6cb4405631b7205bdcc8c6bfa3f`

```lean
theorem Poincare4DModern.Outer.exists_w2_wallTrapped_sameCrit_limit_A5 ...
theorem Poincare4DModern.Outer.w2_sameLevel_of_singleCritMove_A5
    (hMove : Poincare4DModern.Outer.W2SingleCritToExactLevel5D_A5) :
    Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A5
theorem Poincare4DModern.Outer.w2_sameLevel_of_wallTrapped_A5 :
    Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A5 :=
  w2_sameLevel_of_singleCritMove_A5 w2_singleCritToExactLevel_A5
theorem Poincare4DModern.Outer.w2_sameLevel_A1_of_wallTrapped_A5 :
    Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1 :=
  w2_sameLevel_of_wallTrapped_A5

theorem Poincare4DModern.Accept.a5e_closed :
    Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1 :=
  Poincare4DModern.Outer.w2_sameLevel_A1_of_wallTrapped_A5
```

Proof architecture:
- Enumerates all critical points `I := {p : CappedInterior U // IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p}` via `S₀.toBoundedSpread.crit_countable` and `exists_injective_nat I`, choosing `mOf p` with `p ∈ slabO1 S₀.r_sm S₀.slabCut (mOf p)` via `exists_slabO1_of_no_wall`.
- Iteratively applies move (2) (`W2SingleCritToExactLevel5D_A5`, proved unconditionally by `w2_singleCritToExactLevel_A5` with neither `W2LocalDistinctCriticalHeights5D` nor `W2CapFreeSlabs5D` required), moving each `p` once inside compact `Kf ∪ Kx ⊆ slabO5 S₀.r_sm S₀.slabCut (mOf p)` while fixing all other critical values.
- Establishes `LocallyFinite` of the envelope `W n := Subtype.val '' slabO5 S₀.r_sm S₀.slabCut (mOf p)` in `CappedCylinder U` using `slabB5_r_ge`, `slabO1_r_lt`, and `S₀.crit_in_sublevel_finite (M + 2)`.
- Takes the locally eventually constant smooth limit via `exists_w2_wallTrapped_sameCrit_limit_A5`, preserving `Wctrl`, `r_sm`, `slabCut`, `δ_wall`, `critIdx`, and the exact critical set, and proving `W2SameLevel T.toBoundedSpread` from pointwise stabilization after step `e p + 1`.
- Directly discharges `W2WallTrappedSameLevel5D_A1` in S1B's gated consumer `bkkpr20Step1BObligation5D_v2_of_wallTrappedTradesAndLevels` (`BKKPR20_Step1_W2TradeConsumer5D.lean`) and `Accept/S1B.lean`.

#### 3. Concrete Off-Level Decision 8/9 Non-Vacuity Witness (`BKKPR20_Step1_A5_SameLevel_NonVacuity5D.lean`)
SHA-256: `a095fe6c31c938a74ad84496cb80bba0b0414569d9f04935805baf2dcbe34bac`

```lean
theorem Poincare4DModern.Outer.w2_wallTrapped_sameLevel_A5_nonvacuous :
    ∃ (S₀ : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
          w2ModelCappedEndData (Homeomorph.Set.univ Euc4) w2ModelRadius)
      (_ : CappedBoundaryCollarData5D S₀)
      (T : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
          w2ModelCappedEndData (Homeomorph.Set.univ Euc4) w2ModelRadius)
      (_ : CappedBoundaryCollarData5D T)
      (p : CappedInterior (Set.univ : Set Euc4)),
      W2No05 S₀.toBoundedSpread ∧
      IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p ∧
      S₀.F_self p.1 ≠ ((S₀.critIdx p).1 : ℝ) ∧
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ T.slabCut = S₀.slabCut ∧
      T.δ_wall = S₀.δ_wall ∧ T.critIdx = S₀.critIdx ∧
      IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧
      T.F_self p.1 = ((T.critIdx p).1 : ℝ) ∧
      W2SameLevel T.toBoundedSpread
```

Constructs the concrete off-level input `S₀` on `CappedCylinder (Set.univ : Set Euc4)` from `exists_w2_no05_capFree_wallTrapped_topShellPaths_5d` (nudging an existing critical point into `(k + 1/16, k + 1/8)` via `w2_move_wallTrapped_critical_within_index_band` if one exists, or birthing a concrete 2/3 pair inside a wall-free slab via `exists_local_23_birth_in_regular_open_5d` and moving `p₂, p₃` into `(2 + 1/16, 2 + 1/8)` and `(3 - 1/8, 3 - 1/16)` via `move_single_crit_{down,up}_wallTrapped` if regular), then applies `w2_sameLevel_of_wallTrapped_A5` to move `p` onto exact height `((T.critIdx p).1 : ℝ)` with `W2SameLevel T.toBoundedSpread`.

---

## `#print axioms` Output (Continuations 2 & 3)

```
'Poincare4DModern.Accept.a5c_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.exists_wall_trapped_multi_sameHeight_tube_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_move_wallTrapped_critical_to_exact_level_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_singleCritToExactLevel_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.a5d_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_sameLevel_of_singleCritMove_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_sameLevel_of_wallTrapped_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_sameLevel_A1_of_wallTrapped_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.a5e_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.w2_wallTrapped_sameLevel_A5_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Build Commands & Results (Continuations 2 & 3)

All builds ran single-target with `lean_count ≤ 3` (`≤ 10` limit):

| Command (`PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build ...`) | Log | Result |
| :--- | :--- | :--- |
| `lake build Poincare4DModern.Accept.A5c` | `coord_lead/W2/A5/build-a5c-1.log` | PASS (3734 jobs, 2.5s, 0 warnings, standard 3 axioms) |
| `lake build Poincare4DModern.Outer.BKKPR20_Step1_A5_MultiCoreSwap5D` | `coord_lead/W2/A5/build-step1b-m1-2.log` | PASS (3156 jobs, 67s, 0 warnings, standard 3 axioms) |
| `lake build Poincare4DModern.Accept.A5d` | `coord_lead/W2/A5/build-a5d-2.log` | PASS (3687 jobs, 4.7s + 2.3s, 0 warnings, standard 3 axioms) |
| `lake build Poincare4DModern.Outer.BKKPR20_Step1_A5_SameLevelStatement5D` | `coord_lead/W2/A5/build-step1b-stmt-1.log` | PASS (3777 jobs, 3.2s, 0 warnings) |
| `lake build Poincare4DModern.Accept.A5e` | `coord_lead/W2/A5/build-a5e-2.log` | PASS (3782 jobs, 3.2s + 2.1s, 0 warnings, standard 3 axioms) |
| `lake build Poincare4DModern.Outer.BKKPR20_Step1_A5_SameLevel_NonVacuity5D` | `coord_lead/W2/A5/build-step1b-nv-4.log` | PASS (3783 jobs, 15s, 0 warnings, standard 3 axioms) |

---

## Hygiene & Frozen-File Verification

- **Forbidden tokens scan** (case-insensitive across all Continuation 2 & 3 files): `CLEAN_ZERO_MATCHES`.
- **Anonymous `instance` scan** (Decision 11): `CLEAN_ZERO_ANON_INSTANCES`.
- **Frozen file SHA-256 hashes (all verified unchanged)**:
  - `Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridge5D.lean`: `b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498`
  - `Poincare4DModern/Core/TwoScaleDETInterface4D.lean`: `20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533`
  - `Poincare4DModern/Core/TwoScaleProp16Interface4D.lean`: `6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123`
  - `Poincare4DModern/Final/MasterReduction.lean`: `d3df933bac64d736741765b16ab27488594f673610cd5112e9478897bd4786a`
  - `Poincare4DModern.lean`: `b0f7721e2fb2d7fd35f5164d4ed3fe911e718332b11c80104338509f9eb6bde0`
  - `lakefile.toml`: `fd3e0713f32f72b011f8eaf3226eb948e91127330cc3c3a976c5769bfae8278a`
  - `lake-manifest.json`: `285c0fa13d24cb128505fc7b2165b06973eb002de1f708dd568bb875bbbfca4e`
  - `lean-toolchain`: `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`
- **All A5-owned files**:
  - Step 2 (Original + Cont. 1 + Cont. 2 Part 1):
    - `Poincare4DModern/Outer/BKKPR20_Step2_A5_ControlledSimultaneousShrink5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step2_A5_SingleSlideBlockIter5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step2_A5_ZonesAndPasting5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step2_A5_StridedRoundsAndReduction5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step2_A5_SingleSlideUpper5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step2_A5_SingleSlide_NonVacuity5D.lean`
    - `Poincare4DModern/Accept/A5.lean`
    - `Poincare4DModern/Accept/A5c.lean`
  - Step 1B (Cont. 2 Part 2 + Cont. 3):
    - `Poincare4DModern/Outer/BKKPR20_Step1_A5_MultiCoreSwap5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step1_A5_SingleCritToLevel5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step1_A5_SameLevelStatement5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step1_A5_SameLevelClosure5D.lean`
    - `Poincare4DModern/Outer/BKKPR20_Step1_A5_SameLevel_NonVacuity5D.lean`
    - `Poincare4DModern/Accept/A5d.lean`
    - `Poincare4DModern/Accept/A5e.lean`
  - One-time Decision 11 authorized 1-line instance naming edit (Cont. 2 Part 1 only):
    - `Poincare4DModern/Outer/BKKPR20_Step2_BlockState5D.lean:17`
    - `Poincare4DModern/Outer/BKKPR20_Step2_BlockIteration5D.lean:17`
