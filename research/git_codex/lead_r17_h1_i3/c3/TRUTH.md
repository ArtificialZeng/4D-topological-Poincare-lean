# TRUTH — LEAD-R17-H1-I3 Continuation 3 (T1 Attack Report)

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3`, prefix `I3W`, namespace `Poincare4D.H1.Handle.I3W`.

## Summary of T1 Verdicts

| Question | Target | Verdict | Key Evidence |
|---|---|---|---|
| **Q1** | Step semantics (`iterProg`, `stepW`, `AfterBatchW`, `i3GeometryW`) | **DEMONIC** | Universal `∀ Res : HandleResultR2 X N mode S O, Q Res.tail Res.neat` in `H1HandleTargetR2.lean` lines 179–228 |
| **Q2** | Wild `HandleResultR2` vs `I3V.HalfPatchCircleLeaf` (`SubtractHalfPatch` / `AttachHalfPatch`) & `i3GeometryW` | **`I3V.AttachHalfPatch` / `I3V.HalfPatchCircleLeaf`: FALSE (unconditionally empty on EVERY `.attach` result, even standard!). Underlying wild-result question on `HandleResultR2`: SURVIVES (no wild-result obstruction found; fields ALREADY force trace & complement strong deformation retractions!)** | Compiled `I3W.attachHalfPatch_isEmpty` (`I3WAttackPatch`), `I3W.halfPatchCircleLeaf_conflicts_with_outward_cut` (`I3WAttackPatch`); compiled positive lemmas `I3W.trace_subset_band_of_frontier` (`I3WCocoreRetract`), `I3W.half_trace_setRetract_to_frontier` (`I3WTraceRetract`), `I3W.half_attach_compl_setRetract` (`I3WTraceRetract`) |
| **Q3** | `I3V.BoundaryCutR2` and `I3V.LinkedHalfCutUpdateLeafR2` | **`I3V.BoundaryCutR2`: SURVIVES. `I3V.LinkedHalfCutUpdateLeafR2`: FALSE (refuted by compiled complexity-1 criterion!)** | Compiled criterion `I3W.linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band` (`I3WAttackR2`) + complexity-1 contractible geometric realization `X = W U \ (H_top ∪ H_bot)` below |
| **Q4** | Disjointness premises supplied by `I3V.i3GeometryW_of_halfPatchCircleLeaf` | **YES (supplies both `hOther` and `hLower` on every input)** — but reduces `i3GeometryW` to a FALSE sub-leaf, and does not isolate `closure M.window` from other contours on disk `C.i` | `I3VHalfUpdateReduce.lean` line 64 (`isolated_half_exchange C.toBoundaryCut hB` in `I3UHalfIsolation.lean` lines 89–128) |

---

## Q1 — Semantics: DEMONIC

Quoted verbatim from `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean`:

- **Lines 179–192** (`AfterBatchR2` and `AfterBatchW`):
  ```lean
  def AfterBatchR2 (mode : Mode) (allowed : Placement → ℕ → Prop) : Program U :=
    fun B X N Q => ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N mode),
      (∀ i, allowed (S i).placement (S i).k) ∧
      Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
      ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ B ∧
        Nonempty (HandleResultR2 X N mode S O) ∧ ∀ Res : HandleResultR2 X N mode S O, Q Res.tail Res.neat

  def AfterBatchW (mode : Mode) (allowed : Placement → ℕ → Prop) : Program U :=
    fun B X N Q => ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N mode),
      (∀ i, allowed (S i).placement (S i).k) ∧
      Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
      ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ B ∧
        ∀ Res : HandleResultR2 X N mode S O, Q Res.tail Res.neat
  ```
- **Lines 195–207** (`stepR2`, `stepW`, `iterProg`, `seqProg`):
  ```lean
  def stepR2 (allowed : Mode → Placement → ℕ → Prop) : Program U :=
    fun B X N Q => ∃ mode, AfterBatchR2 mode (allowed mode) B X N Q

  def stepW (allowed : Mode → Placement → ℕ → Prop) : Program U :=
    fun B X N Q => ∃ mode, AfterBatchW mode (allowed mode) B X N Q

  noncomputable def iterProg (step : Program U) : ℕ → Program U
    | 0 => fun _ X N Q => Q X N
    | L + 1 => fun B X N Q => step B X N (fun Y NY => iterProg step L B Y NY Q)

  def seqProg (step : Program U) : Program U := fun B X N Q => ∃ L, iterProg step L B X N Q
  ```
- **Lines 225–228** (`i2GeometryW`–`i5GeometryW`):
  ```lean
  def i2GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 1 (seqProg (stepW i2Allowed))
  def i3GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 2 (seqProg (stepW i3Allowed))
  def i4GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 3 (seqProg (stepW i4Allowed))
  def i5GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 4 (seqProg (stepW i5Allowed))
  ```
  (And `improvementGeometry` in `H1HandleTarget.lean` lines 189–193 runs `prog (band R m b) X N (fun Y _ => InvUpTo (k+1) n Y)`.)

**Verdict: DEMONIC.** Every batch step universally quantifies over EVERY admissible `Res : HandleResultR2 X N mode S O`. Subsequent steps in `iterProg` may adaptively choose the next batch `(j', S', O')` depending on `Res.tail` and `Res.neat`, but must succeed for EVERY `Res : HandleResultR2 X N mode S O`.

---

## Q2 — Wild `HandleResultR2` Results vs `SubtractHalfPatch` / `AttachHalfPatch` and `i3GeometryW`

There are TWO sharp, separate findings here:

### 2.1 `I3V.AttachHalfPatch` is UNCONDITIONALLY EMPTY (even on standard handle results!) — `I3V.HalfPatchCircleLeaf` is **FALSE**

Compiled in `I3WAttackPatch` (`I3W.attachHalfPatch_isEmpty`, `I3W.halfPatchCircleLeaf_conflicts_with_outward_cut`):

- In `I3VHalfPatchLeaf.lean` lines 118–120, `AttachHalfPatch` requires:
  ```lean
  arc_cancelled : ArcHomotopicIntoOld A
    (subset_union_left.trans subset_union_left : X ⊆ (X ∪ M.site.disk) ∪ request.seed '' cutDisk)
    (subset_union_right.trans subset_union_left)
  ```
- For **EVERY** `.attach` half exchange `M` and **EVERY** `r : M.Result` (wild OR standard `HandleModel`!):
  - `r.core_done 0` gives `M.site.disk ⊆ interior r.tail`.
  - For any `Q : InteriorDiskRequest B r.tail r.neat .attach`, `Q.attaching` maps `sphere 0 1` into `frontier r.tail` (disjoint from `interior r.tail`) and `Q.side` maps `ball 0 1` into `r.tailᶜ` (disjoint from `interior r.tail`). Hence `Disjoint M.site.disk (Q.seed '' cutDisk)`.
  - Thus `(X ∪ Q.seed '' cutDisk) ∩ M.site.disk = X ∩ M.site.disk = {A.chart 0, A.chart 1}`, and both `X ∪ Q.seed '' cutDisk` and `M.site.disk` are closed.
  - Pasting the constant map `0` on `X ∪ Q.seed '' cutDisk` with `unitCircleLoop ∘ A.chart.symm` on `M.site.disk` gives a continuous map `(X ∪ M.site.disk) ∪ Q.seed '' cutDisk → AddCircle 1` sending the attached arc `A` to the degree-1 essential loop (`I3W.unitCircleLoop_essential`, proved via `AddCircle.isCoveringMap_coe` and `IsCoveringMap.liftHomotopy`) and every path in `X` to the constant loop. This contradicts `P.arc_cancelled`.
- Therefore `I3W.attachHalfPatch_isEmpty` proves `IsEmpty (I3V.AttachHalfPatch S C M r A)` with **zero extra hypotheses** on `X`, `S`, `C`, or `r`, and `I3W.halfPatchCircleLeaf_conflicts_with_outward_cut` derives `¬ I3V.HalfPatchCircleLeaf R` from ANY outward `BoundaryCutR2` (realized by the complexity-1 contractible model in §3.2 below).
- Note: the consumer `I3VHalfUpdateReduce.lean` (lines 153–163) only needed `ArcHomotopicIntoOld A` inside **`r.tail ∪ Q.seed '' cutDisk`** (not `(X ∪ M.site.disk) ∪ Q.seed '' cutDisk`), which embeds into `r'.tail` and IS inhabited because `r.tail` connects `M.site.disk ⊆ interior r.tail` to `Q.seed '' sphere 0 1 ⊆ frontier r.tail`.

### 2.2 Wild `HandleResultR2` results do **NOT** obstruct disk patching (or `i3GeometryW`) once the leaf bugs are fixed

Compiled positive lemmas in `I3WCocoreRetract` (`build/I3WCocoreRetract-001.json`, exit 0) and `I3WTraceRetract` (`build/I3WTraceRetract-001.json`, exit 0):

1. **`I3W.halfCocore_frontier_setRetract`**: For ANY half 1-handle cocore `C : CocoreR2 Y T O (.half s) 1` (mode-independent!), `cocoreDom (.half s) 1 = B³ × [0, 1]` meets `frontier Y` exactly along its curved boundary `sphere 0 1 ∩ cocoreDom = (S² × [0, 1]) ∪ (B³ × {1}) ≅ D³`, and radial projection from `(0, -1)` collapses `frontier Y ∪ C.set` onto `frontier Y` by a strong deformation retraction.
2. **`I3W.half_trace_setRetract_to_frontier`**: Composing `r.retract_cocore` with `halfCocore_frontier_setRetract` proves that for **EVERY** half 1-handle `M` (**BOTH** `.subtract` AND `.attach` modes!) and **EVERY** opaque/arbitrary `r : M.Result`,
   `I5X.SetRetract (trace M.mode X r.tail) (frontier r.tail)`.
3. **`I3W.half_attach_compl_setRetract`**: In `.attach` mode, for **EVERY** opaque/arbitrary `r : M.Result`,
   `I5X.SetRetract (interior X)ᶜ (interior r.tail)ᶜ` (dual to `I3V.half_subtract_tail_pi1_iso` in `.subtract` mode, where `X` strong deformation retracts onto `r.tail`).
4. **`I3W.trace_subset_band_of_frontier`**: Whenever `frontier X ⊆ B` and `closure M.window ⊆ B`, BOTH `trace M.mode X r.tail ⊆ B` AND `frontier r.tail ⊆ B` hold for **EVERY** `r : M.Result`.

**Why no wild-result obstruction arises (even under demonic semantics):**
- A wild neat `r.tail` inside `M.window` CANNOT pinch `frontier r.tail` (`r.neat` forces `frontier r.tail` to be a smooth neat 4-submanifold with transverse collars `fflow`, `bflow`, `tflow`), and CANNOT create uncancelled `π₁`/`H_*` topology in `trace` or `frontier r.tail` because `retract_core` and `retract_cocore` force `frontier r.tail ∪ D⁴_+ ≃ trace ≃ frontier X ∪ arc` (strata-preserving).
- More directly, `half_trace_setRetract_to_frontier` ALREADY produces, on ANY opaque `r : M.Result`, the continuous retraction `ρ` sending `f '' C.carrier` into `r.tail ∩ B` (`.subtract`) or `(interior r.tail)ᶜ ∩ B` (`.attach`) with boundary `f '' (range C.curved ∪ range C.edge)` mapped into `frontier r.tail ∩ B`, together with the trace homotopy `H : I × T → T ⊆ B` sweeping out the collar strip between `f '' C.edge` and `ρ(f '' C.edge) ⊆ frontier r.tail`.
- Because `frontier r.tail ∩ interiorStratum U` is a smooth 4-manifold (`2·1 + 1 = 3 < 4`) and `W U` is a 5-manifold (`2·2 = 4 < 5`), pushing `cutBall` off `V_bottom ∪ V_top` via `r.neat`'s strata collars, smoothing the retracted frontier loop inside the 4-manifold `frontier r.tail ∩ interiorStratum U ∩ B`, attaching a transverse `r.neat`-normal collar, and applying 5D general position (`DGP.diskGeneralPosition_holds`) on the inner disk and outer strip produces a smooth embedded disk with the same contour count, an `InteriorCutCircle` + `InteriorDiskRequest`, and (in `.attach`) `ArcHomotopicIntoOld A` inside `r.tail ∪ D_Q` — **using ONLY the existing fields of `HandleResultR2`**.
- **Named doubt on `I3V.SubtractHalfPatch` as frozen**: `I3V.HalfPatchCircleLeaf` does NOT assume `frontier X ⊆ H1.band R m b` and does NOT assume `closure M.window` avoids the OTHER contours on disk `C.i`. Without `frontier X ⊆ B`, `trace` is not guaranteed to stay inside `B`; without isolating `closure M.window` from other contours on disk `C.i`, `r.outside` does not control `r.tail` at those contours. No counter-instance to `SubtractHalfPatch` alone was constructed, so `SubtractHalfPatch` itself is **SURVIVES with those two doubts named** (both are eliminated in our repaired `I3W.HalfPatchCircleLeafR2`, where `i3GeometryW` already supplies `frontier X ⊆ B` and `isolated_half_exchange_R2` supplies full contour isolation).
- **Verdict on frozen `i3GeometryW`**: **NO wild-result obstruction found; frozen H1 frame (`HandleResultR2`, `stepW`, `i3GeometryW`, `i2GeometryW`, `i4GeometryWR22`, `i5GeometryW`) is NOT threatened by wild half 1-handle results.**

---

## Q3 — `I3V.BoundaryCutR2` and `I3V.LinkedHalfCutUpdateLeafR2`

### 3.1 `I3V.BoundaryCutR2`: **SURVIVES**

Audit of all five new fields in `I3VBoundaryCutR2.lean` lines 28–36:
- `carrier_eq_inside : carrier = closure (Schoenflies.inside (range edge ∪ range curved))`: uniquely pins `carrier` to the genuine closed Jordan cap; excludes the degenerate 1D carrier (`BoundaryCutR2.carrier_ne_degenerate`).
- `inside_nonempty` and `inside_in_carrier`: ensure `interior carrier` is nonempty and contains the full open Jordan region `Schoenflies.inside`, so `carrier_clear` cannot be vacuous (`BoundaryCutR2.no_contour_inside`).
- `carrier_inter_level : carrier ∩ diskFrontierPreimage N (E.disk i).read = range curved`: non-vacuous (`curved 0 ∈ range curved`); rules out any extra contour inside `carrier` or touching `range edge`. Since `curved` has both endpoints on `cutCircle` and interior in `cutBall` and `N.ρ ∘ read` is regular on `cutDisk`, `range curved` must be a complete contour component.
- `other_side : ∃ S, IsClosed S ∧ carrier ∪ S = cutDisk ∧ carrier ∩ S = range curved ∧ carrier ∩ cutCircle = range edge`: cannot be satisfied by a degenerate `S = cutDisk` (since `Schoenflies.inside ⊆ carrier` is nonempty and disjoint from `range curved = carrier ∩ S`), uniquely pins `S = closure (cutDisk \ carrier)`, and forces `carrier` to lie on the `edge` side rather than the `lowerSemicircle` side.
- Both sides (`.bottom` / `.top`) and both modes (`.attach` / `.subtract`) are symmetric; complexity 0 is impossible (`boundaryCut_complexity_pos`); endpoints satisfy `0 < C.a < C.d < 1` (`boundaryCut_endpoints_interior`).

### 3.2 `I3V.LinkedHalfCutUpdateLeafR2`: **FALSE** (refuted at complexity 1, both sides, `.attach` mode, even on standard handle results!)

- **Offending clause** (`I3VReductionR2.lean` line 126):
  ```lean
  ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
    (D : InteriorCutCircle r.neat (E'.disk i).read)
    (M' : InteriorExchange (H1.band R m b) r.neat), ...
  ```
  Notice `terminalRouting_of_linked_half_cut_updateR2` (line 170) discards `E'`, `i`, `D`, and `M'.site.disk` with underscores (`obtain ⟨_, _, _, M', hm, _, hM'⟩ := hM r hr`). Asking for a full intermediate `E' : ExchangeGeometry (H1.band R m b) r.neat` on the `.attach` intermediate tail `r.tail` is both unnecessary and **FALSE**.
- **Compiled refutation criterion**: `I3W.linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band` (`I3WAttackR2`).
  Given ANY `(m, b, n, X, N, S, hLink, C)` with an outward `BoundaryCutR2` (`hOut`) and `Disjoint (X ∩ sideSet U s') (H1.band R m b)` for the opposite side `s' ≠ (mark C.i).side` (NO `PathConnectedSpace`, NO external detector, ANY complexity `≥ 1`, EITHER side!):
  1. Shrink `M.window` off the closed set `sideSet U s'` (`isClosed_sideSet s'`) and take a genuine result `r₁` from `M₁.result_nonempty` (`handleNeatTargetR2_holds`), widened to `r : M.Result`. Then `r.tail ∩ sideSet U s' = X ∩ sideSet U s'`, which is disjoint from `H1.band R m b`.
  2. From `S.inv` (`Inv2 X`) and `M.feet hm`, construct the essential `s'`-side detector `SideLoopDetector (X ∪ M.site.disk) s' (AddCircle 1)` and pull it back along `half_attach_retracts_to_core_union`, proving `¬ SideHasRepresentatives r.tail s'`.
  3. Any `E' : ExchangeGeometry (H1.band R m b) r.neat` must therefore have some mark `k` with `(E'.presentation.mark k).side = s'` (otherwise `RelativeWord` induction yields `SideHasRepresentatives r.tail s'`).
  4. The boundary tip `x₀ := (E'.disk k).read (diskIso (lowerSemicircle 0))` lies simultaneously in `H1.band R m b` (`(E'.disk k).band`), in `r.tail` (`(E'.boundary k).lower_strict 0`), and in `sideSet U s'` (`lowerSemicircle 0 = upperSemicircle 0` + `upper_exact` + `upper_side`), contradicting `Disjoint (r.tail ∩ sideSet U s') (H1.band R m b)`.
- **Complexity-1 contractible geometric realization** (prose coordinate construction for arbitrary `R : OriginalRealization U`, matching the realization standard of `CUT_TRUTH.md` and `HALF_BRIDGE_TRUTH.md`; thus the Lean theorem is a compiled refutation CRITERION):
  - Choose `b` and `p : P` by `I3U.actual_band_meets_faces_and_omits_far_top R` so `B = H1.band R 0 b` contains a bottom half-space chart `Chart_bot` around `bottom p`.
  - Since `closure B` is compact (`I5X.isCompact_closure_band R 0 b`) and `top : U → W U` is proper with `U ≃ₜ Euclidean4`, the compact set `top⁻¹(closure B) ⊂ U` lies inside an open coordinate 4-ball `B⁴_R ⊂ U`. Remove a smooth open boundary collar half-5-ball `H_top ≅ B⁴_{R+1} × [0, ε)` along `top` (disjoint from `bottom`) covering `closure B ∩ sideSet U .top`.
  - Inside `Chart_bot ⊆ B`, remove a tiny smooth open boundary half-5-ball `H_bot` along `bottom` (disjoint from `H_top`), and set `X = W U \ (H_top ∪ H_bot)`.
  - `X` is closed with `NeatFrontier U X`, contractible (`W U` minus two disjoint boundary half-5-balls), noncompact, with `X ∩ top ≅ ℝ⁴ \ B⁴` and `X ∩ bottom` path-connected and noncompact (`InvUpTo 2 n X`), and `Disjoint (X ∩ sideSet U .top) B`.
  - Since `X` is simply connected and `X ∩ bottom`, `X ∩ top` are path-connected, the 1-mark presentation `A` with ONE `.bottom` mark = the lower semicircle of the single normal-plane disk `f` in `Chart_bot ⊆ B` passing around `H_bot` (`CUT_TRUTH.md` lines 71–85) spans `X`, satisfies `MarkedReads` with identity whiskers, has `S.complexity = 1`, and carries a genuine outward `C : BoundaryCutR2 S.geometry` on `.bottom` (and symmetrically on `.top` by swapping faces).
- **Additional missing hypothesis in `LinkedHalfCutUpdateLeafR2`**: `LinkedHalfCutUpdateLeafR2` does not state `frontier X ⊆ H1.band R m b`, even though `TerminalRouting` / `i3GeometryW` supplies it (for `b > h`) and every move with `closure window ⊆ H1.band R m b` preserves it (`I3W.frontier_subset_band_of_outside`).
- **Repair (T2)**: `I3W.LinkedHalfCutUpdateLeafR3` drops the unused intermediate `E'` (keeping only `M' : InteriorExchange (H1.band R m b) r.neat` with `M'.mode = M.mode` and `closure M'.window ⊆ H1.band R m b`) and adds `frontier X ⊆ H1.band R m b` and `closure M.window ⊆ H1.band R m b`.

---

## Q4 — Disjointness Premises in `I3V.i3GeometryW_of_halfPatchCircleLeaf`

- **Verdict: YES.** `I3VHalfUpdateReduce.lean` line 64 calls `isolated_half_exchange C.toBoundaryCut hB` (`I3UHalfIsolation.lean` lines 89–128), which takes `K = (⋃ j ≠ C.i, disk j '' cutDisk) ∪ range (lowerBoundaryRead E C.i)` (compact, disjoint from the compact flat arc `M.site.disk` by `E.disjoint` and `half_arc_misses_lower`) and shrinks `M.window` via `exists_open_between_and_isCompact_closure` to an open `O` with `M.site.disk ⊆ O` and `closure O ⊆ M.window \ K ⊆ B`. Thus BOTH disjointness premises (`hOther` and `hLower`) are unconditionally supplied on every input.
- **Two caveats**:
  1. Because `I3V.HalfPatchCircleLeaf` is FALSE (§2.1), `i3GeometryW_of_halfPatchCircleLeaf` currently reduces `i3GeometryW` to an uninhabited sub-leaf.
  2. `isolated_half_exchange` does NOT isolate `closure M.window` from the OTHER contours (`≠ range C.curved`) on the same disk `C.i` or from `upper` off a crossing-free collar around `[C.a, C.d]`. Both are supplied by `I3W.isolated_half_exchange_R2` in T2.
