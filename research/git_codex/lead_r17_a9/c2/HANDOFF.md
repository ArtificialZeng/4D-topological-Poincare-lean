# HANDOFF — LEAD-R17-A9 continuation 3 (`c2`)

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2`
Status: **CLOSED — open leaves: 2 → 0**. All 10 tail modules (`A9ZCollarSeam` through `A9ZAudit`) are moved out of `dev/unbuilt/` and officially built with exit 0 (build `001` each), leaving 22/22 exit-0 modules in `c2/source/` (the 12 c2 modules untouched). Both canonical R2 inhabitants of the frozen geometry record `Row3GeometryR32` — negative pin and positive pin — are delivered as **closed terms** on the adopted uniform support `joinSupportR2`, using `standardCharts Plane` for both signs, verified by exact frozen-type checks (`A9ZAudit-001.json`) and a full 22-module, 534-constant meta audit (`dev/probe/ConstAudit.lean`, run `003-ConstAudit`, 0 violations).

---

## 1. GATE ROOTS

| Target | Fully Qualified Declaration & Exact Type | Class | Module / Receipt |
|---|---|---|---|
| c2 T0(a) | `Poincare4D.A9Y.Row3GeometryR32.mono : ∀ {Q S B B'}, Row3GeometryR32 Q S B → (∀ a, B a ⊆ B' a) → (∀ a, IsClosed (B' a)) → Row3GeometryR32 Q S B'` | **PROVED** | `A9ZSupportMono` / `c2/build/A9ZSupportMono-001.json` |
| Adopted support | `Poincare4D.A9Y.joinSupportR2 : ∀ {Q}, BendNeighborhoodR32 Q` (`joinSupportR2_closed`, `joinSupport_subset_R2`) | **PROVED** | `A9ZSupportR2` / `c2/build/A9ZSupportR2-001.json` |
| **T2 gate root (negative pin)** | `Poincare4D.A9Y.negativePinnedGeometryR2 : Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2` | **PROVED** | `A9ZInhabitantsR2` / `c2/build/A9ZInhabitantsR2-001.json` |
| **T2 gate root (positive pin)** | `Poincare4D.A9Y.positivePinnedGeometryR2 : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2` | **PROVED** | `A9ZInhabitantsR2` / `c2/build/A9ZInhabitantsR2-001.json` |
| Audit witness | Exact frozen-type `#check` + `#print axioms` | **PROVED** | `A9ZAudit` / `c2/build/A9ZAudit-001.json` |

All 22 modules in `c2/source/` have exit-0 receipts matching current source and `.olean` SHA-256, `≤ 300` lines, `≤ 2` builds, zero forbidden tokens, joint-import exit 0, zero `_unsafe_rec` / `isUnsafe` / `partial` / `implemented_by` across all 534 constants, and axioms strictly `[propext, Classical.choice, Quot.sound]`. See `c2/TRUTH.md`.

---

## 2. Non-Vacuity Labels

- **`Row3GeometryR32 Q S B` (frozen record, `A9XStatementsR32.lean:20`)**: now **NON-VACUOUS** on **both** canonical R2 pins and both kink signs:
  - Negative pin producer: `Poincare4D.A9Y.negativePinnedGeometryR2` (`A9ZInhabitantsR2-001.json`), on `negativeUnaryTower`, `negativePinnedR2.smoothStage`, `joinSupportR2`.
  - Positive pin producer: `Poincare4D.A9Y.positivePinnedGeometryR2` (`A9ZInhabitantsR2-001.json`), on `unaryTower`, `positivePinnedR2.smoothStage`, `joinSupportR2`.
- **`CollarPortParams S a` (`A9ZCollarCoreDef-002.json`)**: **NON-VACUOUS** for every tree `Q` and port `a` via `collarPortParams S hSeam a` (`A9Y.smoothStageWithSeamRead Q 2` in accepted parent `A9YSupplierR2`).
- **`Row3GeometryR32.mono` (`A9ZSupportMono-001.json`)**: **NON-VACUOUS** (directly applicable to `negativePinnedGeometryR2` and `positivePinnedGeometryR2`).
- **Downstream R3.2 targets** (`a9TargetR32`, `CapInteriorSmoothingTargetR32`, `ParallelCapWhitneyPairingTargetR32`, `torusCompressionBridgeTargetR32`): their `Row3GeometryR32` input is now **NON-VACUOUS** on both canonical pins (every row-8 leaf quantifying over `E : Row3GeometryR32 Q S B` is now inhabited on the canonical R2 pins of both signs).

---

## 3. REDUCED Results

None. Both gate roots are closed unconditional terms.

---

## 4. REFUTED Statements

None new in `c2`/`c3` (parent R2 refutations in read-only `lead_r17_a9` remain intact).

---

## 5. NOT BUILT Material and Where It Is

None. All 10 drafts from `c2/dev/unbuilt/` were moved into `c2/source/` and officially built exit 0 (`c2/dev/unbuilt/` is empty).

---

## 6. What To Do Next and What the Lead Must Decide

1. **Accept the `c2/` packet**: 22 modules in `c2/source/` (12 from c2 untouched + 10 tail modules from c3), closing row 8's `Row3GeometryR32` vacuity gap on both canonical R2 pins (`negativePinnedGeometryR2` and `positivePinnedGeometryR2`).
2. **Next mathematical steps (documented in `c2/GENERAL.md`)**:
   - **Multi-port / arbitrary low-nonterminal tree `Row3GeometryR32`**: Almost the entire collar construction (`A9ZSupportR2` through `A9ZCollarTorus`) is already per-port for arbitrary `Q`, `a`, `childCount Q 1 a`, and both signs. Only four fields need non-unary proofs: `core_disjoint` (sibling-port separation in one `FiniteKinkPlumbing` block), `other_core` (sibling-port separation from `localInclusion _ a.2`), `crossings` (`count := childCount Q 1 a` instead of `1`), and `core_based` (paths in `Complement Q` from a shared `base` to each `collarCore a 0`).
   - **Lead decision for porting B4/B5 from R3 to R3.2** (detailed in `c2/GENERAL.md` §(b)): Of the three old R3 uses of `E.core_image`:
     - `R3CB4Initial.lean:98` is already replaced by frozen record fields `E.core_off_boundary` and `E.core_disjoint`.
     - `R3CB4InitialCrossings.lean:140` has no replacement in abstract `Row3GeometryR32 Q S B` for arbitrary `B`, but is replaced on `B = joinSupportR2` by `E.core_track_fixed` + `E.core_track_one` (and `collarCore_disk` / `collarCore_normalCrossings`).
     - **`R3CB5LowerGerm.lean:125, 133, 177`** (`spine_agrees_near_lower` against the literal `lowerSpine D 2`): **nothing replaces it yet**, because `joinSupportR2` (like cont5's `joinSupport`) is non-compact and `collarCore` retains positive depth `D(u) = Dmax > 0` as `u → 0` (`‖z‖ → ∞`). **The lead must decide** whether B5's R3.2 port (i) targets the smoothed initial spine `E.spine := lowerSpine D 1 ∪ ⋃ a, Subtype.val '' range (E.core a)` and connects `lowerSpine D 2` to `E.spine` via the proper track `E.core_track`, OR (ii) requires a compact-support bend tapering `D(u) → 0` near `u = 0`.
