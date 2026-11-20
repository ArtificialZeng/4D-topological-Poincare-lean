# Independent Review of B2 Collar-Band Contract (R3 and R3b)

**Scope reviewed:** `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2_chain_r16`:
- Superseded early R3: `source/B2CStatementsR3.lean` (81 lines, `STATEMENT_FREEZE_R3.sha256` OK)
- Frozen collar-band R3: `collar_band/source/B2CStatementsR3.lean` (160 lines, `collar_band/STATEMENT_FREEZE_R3.sha256` OK, `B2CAuditR3` exit 0: 531 roots, 74,146 decls, axioms `[propext, Quot.sound, Classical.choice]`)
- Provisional active-window R3b: `active_window/source/B2CStatementsR3b.lean` (108 lines, `active_window/STATEMENT_FREEZE_R3b.sha256` OK; no `REFREEZE_NOTE_R3b.md` or `B2CAuditR3b` present yet)
- Supporting docs & proofs: `REFREEZE_NOTE_R3.md`, `LANE_STATUS.md`, `collar_band/source/{B2CActiveStripBandR3.lean, B2CActiveCancellationR3.lean, B2CStripBoundaryObstructionR3.lean, B2CProductBandCounterexamplesR3.lean, B2CProductAmbientPairR3.lean, B2CReferenceRegularEndsR3.lean, B2CDualBandR3.lean, B2CAuditR3.lean}`, `active_window/proof/source/{B2CClearanceR3b.lean, B2CProductNativePairR3b.lean, B2COrderingAmbientR3b.lean, B2CProductDynamicsBoundR3b.lean}`.

---

## 1. Verdict

- **`source/B2CStatementsR3.lean` (early R3): `REJECT`** (superseded; lacks the `δ`-band, so our earlier Break 3 still fires).
- **`collar_band/source/B2CStatementsR3.lean` (frozen R3): `REJECT`** (faithful transcription of our §2.4 clause 3, which the author rightly refuted: whole-collar `G.V = S.V` on `D.N` makes `B2S7R3` **VACUOUS** and `B2CBandCutoff` **EMPTY** on `productBoundaryR2` and on every triad whose `Z.lower` or `Z.upper` contains a relatively open patch of `nativeModel.boundary (W U)`).
- **`active_window/source/B2CStatementsR3b.lean` (provisional R3b): `ACCEPT WITH CHANGES`**.
  - **Mathematical verdict on the active-window repair (`B2CActiveStripBand`):** **SOUND.** Restricting `G.V = S.V` to `(closure D.N ∩ Z.carrier) ∩ S.f ⁻¹' Icc a b` resolves the physical-boundary vacuity **without re-opening any of the four breaks** from our earlier review (`REVIEW_B2R2.md` §2.3).
  - The mandatory changes below are packaging, audit, and non-vacuity hygiene edits (no mathematical flaw found in `B2S1R3b`–`B2S8R3b` or `B2R3b`).

---

## 2. Does Active-Window Equality (`B2CActiveStripBand`) Re-Open Any of the Four Breaks?

### 2.1 Why whole-collar equality (`collar_band/source/B2CStatementsR3.lean:72`) failed
The author's refutation in `B2CStripBoundaryObstructionR3.lean:29-67` (`native_full_alignment_impossible_at_physical_markR3`) and `:79-112` (`product_full_fixed_strip_impossibleR3`, `product_literal_cutoff_emptyR3`, `product_literal_crossing_band_emptyR3`) is **100% genuine**:
- A `RelativeGradientFlow G` is a **complete** flow on the manifold-with-boundary `W U` (`F.flow_interior_iff`), so `G.V` must be tangent to `nativeModel.boundary (W U)`.
- On any relatively open patch `E ⊆ nativeModel.boundary (W U)` where `D.base` is constant (such as `productLower` on `productTriadR2`, or `Z.lower ⊆ bottom U` on the actual bottom H2 chunk `Yplus 0`), any integral curve of `G.V` stays in `E` near `t = 0`, forcing `dfV(S.f, G.V) = 0`.
- Meanwhile `MorseState.negative` forces `dfV(S.f, S.V) < 0` on all of `Z.carrier \ Crit S`, including `E ⊆ D.N ∩ Z.carrier`.
- Hence `∀ x ∈ D.N, G.V x = S.V x` is impossible whenever `Z.lower` or `Z.upper` meets `∂(W U)` in a relatively open set. On `productBoundaryR2`, `B2CStripBand` is empty (`B2S7R3` is proved vacuously!) and `B2CLiteralBandCutoffSupply` is refuted (`literal_band_cutoff_supply_refutedR3`, `B2CProductBandCounterexamplesR3.lean:122-127`).

### 2.2 Verification of `B2CActiveStripBand` against all four breaks (`REVIEW_B2R2.md` §2.3)
`B2CActiveStripBand` (`B2CActiveStripBandR3.lean:27-33`) requires:
- `a_in : A.δ < a`, `b_in : b < 1 - A.δ`,
- `fixed : ∀ x ∈ closure D.N ∩ Z.carrier, S.f x ∈ Icc a b → G.V x = S.V x`,
- `defect_in : closure {x | S.f x ∈ Icc a b ∧ dfV fiveModel S.f G.V x ≠ -1} ⊆ originalCancellationRoom D`.

Checking each of the four breaks from `REVIEW_B2R2.md`:
1. **Break 1 (collar saturation only in an enclosing collar `C ⊇ D.N`, allowing a protected middle band):** **CLOSED.** `AdmissibleInputR3` (`collar_band/source/B2CStatementsR3.lean:28-56`) still partitions `closure D.N ∩ Z.carrier = low ∪ high ∪ side` with `D.base ≤ δ` on `low`, `D.base ≥ 1 - δ` on `high`, and saturated integral-curve fibers inside `low`, `high`, `side` themselves. The old middle-band counterexample has `IsEmpty (AdmissibleInputR3 D)` (`old_band_counterexample_excludedR3`, `B2CAuditR3.lean:63-66`).
2. **Break 2 (`strip.V` not tied to `S.V` on `D.N`, letting `C.flow` bend into `closure D.N`):** **CLOSED (subtle endpoint stalling also ruled out!).**
   - Because `A.δ < a` and `b < 1 - A.δ`, every point `y ∈ closure D.N ∩ Z.carrier` with `S.f y ∈ Icc a b` has `D.base y = S.f y ∈ (δ, 1 - δ)`, so `y ∉ A.low` and `y ∉ A.high`, hence **`y ∈ A.side`**.
   - On `A.side ∩ S.f ⁻¹' Icc a b`, `B2CActiveStripBand.fixed` gives `G.V = S.V = D.Vref`. By `A.side_fiber` and closed-interval Picard–Lindelöf uniqueness (`b2c_flow_agrees_on_active_side_segment`, `B2CActiveStripBandR3.lean:89-122`), the `G.V`-flow starting at `y ∈ A.side` equals the vertical `D.Vref`-fiber with constant slope `-1` across the entire closed interval `J = [D.base y - b, D.base y - a]`.
   - Could a trajectory hit `A.side` at the closed-window boundary `S.f = a` or `S.f = b`, stall there while `G.V` peels away from `S.V` just outside `[a, b]`, and re-enter `originalCancellationRoom D`? **No:** `active_time_in_unit_segment` (`B2CActiveStripBandR3.lean:54-85`) proves cleanly that a differentiable antitone function with slope `-1` on `[k - b, k - a]` cannot be flat on any interval abutting `k - b` or `k - a`, so every time `t` with `S.f(F.flow t y) ∈ [a, b]` lies in `J` (`b2c_side_flow_in_active_band_local`, lines 124-134).
   - Running the flow in reverse from any hit in `A.side` shows that any trajectory starting in `originalCancellationRoom D` at height `∈ [a, b]` stays in `originalCancellationRoom D` for all times while `S.f ∈ [a, b]` (`b2c_flow_preserves_active_room_local`, lines 139-182). This yields `hclear_active_bandR3`, `hOld_active_bandR3`, `b2s7R3b_holds` (`B2CClearanceR3b.lean:96-98`), and `band_cutoff_room_germR3b` (`:80-92`).
3. **Break 3 (regular non-connecting trajectories entering `L_δ` or `U_δ` inside `(a, b)`):** **CLOSED.** `AdmissibleState A` enforces `∀ x ∈ Crit S, S.f x ∈ Ioo A.δ (1 - A.δ)`, and `B2CActiveStripBand` enforces `A.δ < a`, `b < 1 - A.δ`, so `S.f ⁻¹' Icc a b` is completely disjoint from `A.low ∪ A.high`. The three low critical values `1/16, 1/8, 3/16` are excluded (`review_low_critical_values_excludedR3`).
4. **Break 4 (missing `frontier Z.carrier ⊆ D.N`):** **CLOSED.** `AdmissibleInputR3.frontier_in : frontier Z.carrier ⊆ D.N` (`collar_band/source/B2CStatementsR3.lean:31`) is preserved and used directly in `b2c_flow_preserves_active_room_local:169-172` and `band_cutoff_room_germR3b:84-87`.

### 2.3 Is `B2CActiveStripBand` compatible with nonempty `Z.side`?
- **Yes.** Because `G.V` is unconstrained outside `S.f ⁻¹' Icc a b`, `G.V` can be smoothly damped to `0` near `Z.lower ∪ Z.upper` (heights `0, 1 ∉ [a, b]`), avoiding the physical-boundary tangency conflict completely. Along `A.side ∩ S.f ⁻¹' Icc a b`, on actual H2 chunks `Z.side` lies in `interior (W U)` (and even if `Z.side` met `∂(W U)`, `D.Vref` is tangent to `Z.side`).

---

## 3. Faithfulness, Minimality, Inhabitance, and Open Leaves

- **Faithfulness & minimality:** `B2R3b A` (`B2CStatementsR3b.lean:91-92`) outputs `∃ S : AdmissibleState A, Allowed S.val {2,3} ∧ Ordered S.val`, which forgets directly to `RelativeMorse23 D`. `b2R3b_of_leaves` (`lines 94-106`) assembles the exact Freedman/Milnor chain `B2S1`–`B2S8` with `B2S4R3b := B2S4` (proved) and `B2S5R3b := B2S5` (proved). `B2S7R3b A` is already **proved** unconditionally (`b2s7R3b_holds`, `B2CClearanceR3b.lean:96`).
- **Minor minimality / design notes:**
  - `B2CBandCutoffR3b` (`B2CStatementsR3b.lean:28-52`) is an auxiliary ordering record not referenced by `B2S1R3b`–`B2S8R3b` or `B2R3b`; it still uses a **global** `GradientLikeStrip` on `W U` (which is why `b2s2R3b_of_reference_regular_ends` needs `B2CReferenceRegularEndsBand`, including `compact_band` and `exterior_regular` on all of `W U`). Because `B2S2R3b` itself does not mention `B2CBandCutoffR3b`, `B2S2R3b` is not falsified if `D.base` is irregular outside `Z.carrier`, though an intrinsic chunk-local swap would avoid `B2CReferenceRegularEndsBand`.
  - `B2S8R3b` (`B2CStatementsR3b.lean:83-89`) keeps the same-`A` implication hypotheses `(B2S2R3b A → ... → B2S7R3b A → ...)` inherited from R2/R3; as `B2CDualBandR3.lean:144-181` shows, proving it uses the leaves at `reversedAdmissibleInputR3 A` rather than at `A`. Harmless (provable from universal leaves), not false.
  - `AdmissibleInputR3.low_fiber` and `high_fiber` (`collar_band/source/B2CStatementsR3.lean:43-49`) are not even needed by `B2CActiveStripBand` (since `[a, b] ⊆ (δ, 1 - δ)` already avoids `low ∪ high`), though they are satisfied on genuine A3 face collars and remain useful for whole-state `connecting_orbits_avoid_collarR3`.
- **Inhabitance check (Model vs Actual):**
  - **Product model (`productTriadR2`, where `Z.side = ∅`):** `AdmissibleInputR3`, `B2S1R3b`, `B2S2R3b`, and `NativePair + B2CActiveStripBand` (`exists_product_active_native_pairR3b`, `B2CProductNativePairR3b.lean:79-84`) are **genuinely inhabited**. **Caveat:** (1) On `productTriadR2`, `A.side = ∅`, so `B2CActiveStripBand.fixed` is satisfied vacuously (`B2CProductNativePairR3b.lean:51-52`); (2) `OneCrossing C` on that product pair is not yet finished (dynamics in progress in `B2CProductDynamicsBoundR3b.lean`), so full non-vacuity of `B2S7R3b` is not yet compiled; (3) no compiled witness has `A.side ≠ ∅`.
  - **Actual H2 rounded chunks (`H2FData.RoundedInput`):** **OPEN.** As `REFREEZE_NOTE_R3.md:19-21,59` candidly states, no checked adapter yet produces `AdmissibleInputR3` (in particular `side_fiber` saturation on the rounded closed collar), `B2S1R3b`, or `B2CReferenceRegularEndsBand` on actual H2 chunks.

---

## 4. Exact Mandatory Edits before Final Ratification of R3b

1. **`active_window/source/B2CStatementsR3b.lean:1`:** Make `B2CStatementsR3b.lean` a standalone pure-statements file importing `B2CStatementsR2` (defining `AdmissibleInputR3`, `AdmissibleState`, and `B2CActiveStripBand` directly, without importing the proof module `B2CActiveStripBandR3` or the refuted `collar_band/source/B2CStatementsR3.lean`), and retire both older `B2CStatementsR3.lean` files from active dispatch.
2. **`active_window/` (new files `REFREEZE_NOTE_R3b.md` and `source/B2CAuditR3b.lean`):** Add a freeze note recording the R3 → R3b change and a throwing audit verifying `STATEMENT_FREEZE_R3b.sha256`, axiom closure, and non-vacuity.
3. **Non-vacuity completion (per `COMMON_R16.md`):** Finish the compiled `OneCrossing` witness for `exists_product_active_native_pairR3b` (exercising `B2S7R3b` non-vacuously) and add a small model witness with **nonempty `A.side`** (e.g., `D⁴ × [0, 1]` with `A.side = (D⁴ \ B_{1-δ}) × [0, 1]`) so `B2CActiveStripBand.fixed` is exercised non-vacuously before dispatching the A3 chunk adapter.
