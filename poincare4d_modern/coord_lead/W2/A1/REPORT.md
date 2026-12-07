STATUS: CLOSED (Decision 14a/17: ¬ W2WallTrappedOneFourTrade5D compiled, W2PreparedLeveledTrade5D input non-vacuous, W2WallTrappedSameLevel5D_A1 closed)

# W2-A1 — Final Report & Decision 18 Checkpoint (2026-12-05T14:56Z)

## 1. Executive Summary (for a reader with no memory of this session)

Helper lane **W2-A1** (helper of Codex lane **S1B**, Step 1B of Freedman's 4D topological Poincaré formalization) has completed and compiled all assigned deliverables in `Poincare4DModern/Accept/A1.lean` (`lake build Poincare4DModern.Accept.A1`, exit 0, 3792 jobs, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `instance` declarations, all 4 frozen file hashes intact):

1. **Unconditional compiled refutation of the fixed-wall trade statement (`Decision 14a`, S1B 14:19Z/14:22Z/14:33Z, LEAD 14:42Z):**
   `Poincare4DModern.Accept.a1_fixedWallTrade_refuted : ¬ Poincare4DModern.Outer.W2WallTrappedOneFourTrade5D`
   — Formalizes S1B's explicit smooth Euclidean radial model `fwRad (x, t) = R(x) - A(t) b(u) ψ(x) / 64` on `CappedCylinder (Set.univ : Set Euc4)` with Sard-selected regular cuts `c k ∈ (k + 1 - 1/6400, k + 1 + 1/6400)`, proves all three cap-free chamber grounding clauses via explicit vertical, radial, and spherical geodesic arcs, proves clopen bottom color separation at `u = 1/8` and color merging inside `slabWindow S 0 0`, and discharges `¬ W2WallTrappedOneFourTrade5D` via S1B's compiled `exists_w2_trade_no05_capFree_wallTrapped_of_radial_5d` + `w2_not_wallTrappedOneFourTrade_of_euc4_model`.
2. **Decision 8/9/17 non-vacuity witness of the adopted trade residual `W2PreparedLeveledTrade5D`:**
   `Poincare4DModern.Accept.a1_leveledTrade_input_nonvacuous`
   — Applies `w2WallTrappedSameLevel5D_A1` to the concrete prepared radial source above to produce a genuine `WallTrappedSelfIndexedStructure` on `CappedCylinder (Set.univ : Set Euc4)` satisfying ALL input hypotheses of `W2PreparedLeveledTrade5D` (`δ ≤ 1/8`, `W2No05`, `W2CapFreeSlabs5D`, `HasControlledEndPaths5D S.toBoundedSpread 1`, `W2SameLevel S.toBoundedSpread`) **AND** provably containing an actual index-1 critical point `p` with `(S.critIdx p).1 = 1` and `S.F_self p.1 = 1` (proved by applying `w2_wallTrapped_bottom_color_extends_of_no1` to the merged clopen bottom partition `Q`). Thus the witness is genuinely non-pure-2/3 and cannot be discharged trivially by `w2_leveledTrade_of_already_pure23`.
3. **Standalone canonical same-level statement & unconditional closure (`Decision 13/14a`):**
   - `Poincare4DModern/Outer/BKKPR20_Step1_A1_SameLevelStatement5D.lean` defines the canonical standalone `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1` (imported by S1B's consumer and closed/gated by LEAD via `Accept/A5e.lean`).
   - `Poincare4DModern.Accept.a1_sameLevel_closed : Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1` provides A1's independent compiled slab-by-slab locally finite closure on top of A5's compiled single-critical-point move `w2_move_wallTrapped_critical_to_exact_level_A5` (no upper step bound assumed on `slabCut`).
4. **Compiled finite-layer zig-zag obstruction to the original residual `W2SameLevelPlanHyp5D`:**
   `Poincare4DModern.Accept.a1_zigZag_obstruction` (`:= not_w2SurgeryPlan_sameLevel_of_zigZag_5d`) proves that no `BoundedSpreadMorseStructure5D` with an infinite index-2 zig-zag tail `HasIndex2ZigZagTail5D S` admits a `W2SurgeryPlan5D` reaching `W2Pure23 ∧ W2SameLevel` (which led to the retirement of `W2SameLevelPlanHyp5D` in favor of `W2WallTrappedSameLevel5D_A1`).

---

## 2. Open Residuals (with exact definition file:line)

- **A1-owned residuals:** **NONE (0 open residuals).** All active W2-A1 obligations under Decisions 13, 14, 14a, and 17 are compiled in `Poincare4DModern/Accept/A1.lean`.
- **Parent lane (Step 1B / S1B) remaining residual (not owned by A1):**
  - `Poincare4DModern.Outer.W2PreparedLeveledTrade5D` defined at `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20-29`. (Input non-vacuity with an actual index-1 critical point is now proved and compiled by A1's `a1_leveledTrade_input_nonvacuous`; proving `W2PreparedLeveledTrade5D` itself is S1B/A2's open Step 1B geometry.)

---

## 3. False / Retired Statements & Adopted Replacements

1. **`W2SameLevelPlanHyp5D`** (`Poincare4DModern/Outer/BKKPR20_Step1_W2Reduction5D.lean:196`) — **OBSTRUCTED & RETIRED (Decision 13/14)**:
   - Every finite-layer `FlowBoxBarrierData5D` step (`edit` or `cancel`) leaves an infinite index-2 zig-zag tail `HasIndex2ZigZagTail5D S` invariant (`not_w2SurgeryPlan_sameLevel_of_zigZag_5d`, compiled).
   - **Adopted replacement:** `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1` (`Poincare4DModern/Outer/BKKPR20_Step1_A1_SameLevelStatement5D.lean:18-40`), **CLOSED & GATED** (`Accept/A5e.lean : a5e_closed` and `Accept/A1.lean : a1_sameLevel_closed`).
2. **`W2WallTrappedOneFourTrade5D`** (`Poincare4DModern/Outer/BKKPR20_Step1_W2TradeStatement5D.lean:41`) — **UNCONDITIONALLY REFUTED (COMPILED) & RETIRED (Decision 14a)**:
   - Refuted unconditionally by `Poincare4DModern.Accept.a1_fixedWallTrade_refuted : ¬ Poincare4DModern.Outer.W2WallTrappedOneFourTrade5D` (`BKKPR20_Step1_A1_FixedWallCountermodel5D.lean` + `Accept/A1.lean`). Demanding `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut` is impossible whenever a backward-trapping chamber merges two distinct clopen bottom components.
   - **Adopted replacement:** `Poincare4DModern.Outer.W2PreparedLeveledTrade5D` (`Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20-29`), which drops the fixed-strict-wall requirement on the output while preserving `T.Wctrl = S.Wctrl`, `T.r_sm = S.r_sm`, `W2Pure23 T`, `W2SameLevel T`, and `W2CollarVertical5D C`.

---

## 4. Exact Exported Statements (`Poincare4DModern/Accept/A1.lean`)

```lean
theorem Poincare4DModern.Accept.a1_fixedWallTrade_refuted :
    ¬ Poincare4DModern.Outer.W2WallTrappedOneFourTrade5D

theorem Poincare4DModern.Accept.a1_leveledTrade_input_nonvacuous :
    ∃ (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
      (_ : CappedBoundaryCollarData5D S),
      (∀ t : HalfLine, a2Euc4Delta t ≤ 1 / 8) ∧
      W2No05 S.toBoundedSpread ∧
      W2CapFreeSlabs5D S ∧
      HasControlledEndPaths5D S.toBoundedSpread 1 ∧
      W2SameLevel S.toBoundedSpread ∧
      ∃ p : CappedInterior (Set.univ : Set Euc4),
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
        (S.critIdx p).1 = 1 ∧
        S.F_self p.1 = 1

theorem Poincare4DModern.Accept.a1_sameLevel_closed :
    Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1

theorem Poincare4DModern.Accept.a1_zigZag_obstruction
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S}
    (hZ : HasIndex2ZigZagTail5D S) :
    ¬ W2SurgeryPlan5D (fun S' => W2Pure23 S' ∧ W2SameLevel S') S C
```

### Exact `#print axioms` Output (from `coord_lead/W2/A1/build-accept-a1.log`)

```
'Poincare4DModern.Accept.a1_fixedWallTrade_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.a1_leveledTrade_input_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.a1_sameLevel_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.a1_zigZag_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Compiled Files, SHA-256 Checksums, Build Commands & Results

All 5 active A1 files have fresh `.olean` objects, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`maxHeartbeats`, and ZERO `instance` declarations (Decision 11).

| File | SHA-256 | Status & Key Theorems |
| :--- | :--- | :--- |
| `Poincare4DModern/Outer/BKKPR20_Step1_A1_ZigZagObstruction5D.lean` | `9f7a12f7318c2fb90ecf28df9db0e995bcdb36ef27447860953e11304c1ff6ec` | **COMPILED** — `HasIndex2ZigZagTail5D`, `hasIndex2ZigZagTail_of_edit`, `hasIndex2ZigZagTail_of_cancel`, `not_w2SurgeryPlan_sameLevel_of_zigZag_5d` |
| `Poincare4DModern/Outer/BKKPR20_Step1_A1_SameLevelStatement5D.lean` | `adbd89a758a18544fbdfb56ce17bed927b008d186bfd040c51e9a63c9bca547b` | **COMPILED** — canonical standalone `W2WallTrappedSameLevel5D_A1` (single import `BKKPR20_Step1_W2ZeroFiveClosure5D`) |
| `Poincare4DModern/Outer/BKKPR20_Step1_A1_WallTrappedSameLevel5D.lean` | `5b3cc2174d930faf0aeaa90011266b9b3abac7a33444cc8f138c33590c65b868` | **COMPILED** — `W2SingleCritToLevelMove5D_A1`, `exists_w2_wallTrapped_sameCrit_limit_A1`, `w2_slabO5_family_locallyFinite_A1`, `w2WallTrappedSameLevel5D_of_singleCritMove_A1`, `w2WallTrappedSameLevel5D_A1` |
| `Poincare4DModern/Outer/BKKPR20_Step1_A1_FixedWallCountermodel5D.lean` | `1bb412a8aeb6cc0cc0058506d85faefa57b4afb6bc0cb08076229c76df956580` | **COMPILED** (0 warnings) — `fwR`, `fwU`, `fwB`, `fwPsi`, `fwA`, `fwRad`, `exists_fw_countermodel_source_A1`, `not_w2WallTrappedOneFourTrade5D_A1`, `w2PreparedLeveledTrade5D_input_nonvacuous_A1` |
| `Poincare4DModern/Accept/A1.lean` | `8fd4d66193a46a5b00ee59bd17dc166e94ab743d00794a0d05e8a96168eb3044` | **COMPILED** (0 warnings) — `a1_fixedWallTrade_refuted`, `a1_leveledTrade_input_nonvacuous`, `a1_sameLevel_closed`, `a1_zigZag_obstruction` |

### Build Command & Result
- Command:
  ```bash
  set -o pipefail && PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.A1 2>&1 | tee coord_lead/W2/A1/build-accept-a1.log
  ```
- Result: **EXIT 0**, `Build completed successfully (3792 jobs)`, `Poincare4DModern.Accept.A1` built in 2.5s; log saved at `coord_lead/W2/A1/build-accept-a1.log`.

### Frozen File SHA-256 Verification (`coord_lead/RULES.md`)
All four frozen files are completely untouched and match `coord_lead/RULES.md` verbatim:
- `Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridge5D.lean`: `b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498`
- `Poincare4DModern/Core/TwoScaleDETInterface4D.lean`: `20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533`
- `Poincare4DModern/Core/TwoScaleProp16Interface4D.lean`: `6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123`
- `Poincare4DModern/Final/MasterReduction.lean`: `d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a`

---

## 6. IN PROGRESS, NOT COMPILED (Deferred Draft Kept on Disk per Decision 16)

- **`Poincare4DModern/Outer/BKKPR20_Step1_A1_BirthPairModel5D.lean`** (3,549 lines; **NOT imported by `Accept/A1.lean` or any other file**; contains zero `sorry` and zero `instance`; kept untouched on disk per Decision 16 after LEAD Decision 14 dropped the global `W2SameLevelPlanHyp5D` zig-zag counterexample in favor of the chamber countermodel):
  - **What is complete:** explicit smooth `(2, 3)` birth-pair box model, local Morse charts, `birth_p3_exit_pos_34_A1`, `birth_p3_exit_inner_t1_A1`, `birth_qpert_bwd_tendsto_A1`, `exists_birth_p2_unstable_rays`, `exists_birth_p3_invariant_bump_A1`, and `exists_single_23_pair_box_A1` skeleton.
  - **Exact lines where compilation stopped:**
    1. `exists_birth_p3_exit_circle` (lines 1595–1658): `W.flow 0` rewrite target mismatch at lines 1595 & 1643 (`(fun t => F1 (W.flow t y)) 0` needs beta reduction before `rw [W.flow_zero]`), plus 200k heartbeat timeout at line 1648 (`whnf`) needing helper extraction.
    2. `exists_unshifted_23_pair_A1` (line 2886: `HasFDerivAt.comp_hasDerivAt 0` argument type mismatch; line 3057: `hρ3_inv y hband` needs `have hinv : fderiv ℝ ρ3 y (X1 y) = 0 := hρ3_inv y hband` before `simp only` because `X1` is a `let`).
  - **Nothing in `Accept/A1.lean` depends on this file.**

## 7. Uncompiled Mathematical Claims (Marked Explicitly)

- **None** for any active deliverable. Every statement claimed in Sections 1–5 is fully machine-checked in Lean 4.35.0. (Only the dropped global zig-zag counterexample `¬ W2SameLevelPlanHyp5D` was stopped per Decision 14; its obstruction theorem `not_w2SurgeryPlan_sameLevel_of_zigZag_5d` IS compiled.)

---

## 8. Single Next Step on Resume

1. **Lead gate:** Run the lead gate on `Poincare4DModern/Accept/A1.lean` (`a1_fixedWallTrade_refuted` and `a1_leveledTrade_input_nonvacuous`, which together close the open 14:42Z unconditional negation of `W2WallTrappedOneFourTrade5D` AND the Decision 17 point 5 input non-vacuity requirement for `W2PreparedLeveledTrade5D`).
2. **After gating:** Step 1B's sole remaining mathematical residual is `Poincare4DModern.Outer.W2PreparedLeveledTrade5D` (`BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20-29`, see S1B's `coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md`).
