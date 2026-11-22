# TRUTH — LEAD-R17-H1-I4ARC, T1: Independent Attack on `I4U.I4HomotopicHalfArcLeaf`

Independent audit of the single remaining I4 leaf `Poincare4D.H1.Handle.I4U.I4HomotopicHalfArcLeaf`
(`lead_r17_h1_i4_r24/source/I4UHomotopicHalfArc.lean`, line 174) and its consumers
`I4U.I4Stage2ConnectedHalfPrepLeafR2` and `I4U.i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc`.

- **Overall Verdict: SURVIVES.**
- **Compiled attack probe**: `dev/probe/AttackT1.lean` (`dev/probe/runs/007-AttackT1/log.txt`, exit 0, zero `sorry`, zero warnings).
- **Selected T2 route**: **Route (b)** (Rule 3.4 strengthened supplier) — strengthen the `ARCTransport` arc-site construction (`lead_h1_arc_*`) to retain the path-homotopy class of `A.path` inside `{w : St A | w.val ∈ A.support ∧ N.ρ w.val ≤ N.c}` via straight-line convex-ball homotopies on each `ChartMove` and convex-tube homotopy on the target collar connector, rather than trying to localize a global loop `δ` into a simply-connected open support `O`.

---

## Independent Checks Performed (T1 Items 1–5)

### 1. Constant loop & loops inside `frontierSide (minusSide n) X`
- **Attack**: When `δ = Path.refl xS` or `∀ t, (δ t).val ∈ frontier X`, `δ' = δ` trivially satisfies `(∀ t, (δ' t).val ∈ frontier X ∪ (S 0).disk)` and `Path.Homotopic δ δ'`, **but** the statement still requires an actual `.half (minusSide n)` `k = 1` handle site `(S 0)` with open `O ⊇ (S 0).disk` and `closure O ⊆ band R m b₂`. Could `x₀` be isolated in `frontierSide`, or lack room in `band R m b₂`?
- **Result**: **PASSES (compiled, both signs `n = 1` and `n = 2`)**.
  - `NeatFrontier.bottom_regular` and `NeatFrontier.top_regular` guarantee `N.ρ` is regular at `N.c` along both faces `sideSet U .bottom` (4-manifold `P`) and `sideSet U .top` (4-manifold `U`).
  - Applying `ARC.level_product_chart_via_straightening` (`dim = 3`) in a face chart around `x₀` gives a straightened chart `f : sideSet U s → ℝ³ × ℝ` with `f x₀ = (0, 0)` and `(f w).2 = N.ρ w - N.c`, mapping a neighborhood inside `O` onto a ball around `(0, 0)`. Moving along `(t • v₁, 0)` in `ℝ³ × {0}` produces a distinct point `b ≠ x₀` in `frontierSide s X ∩ O` joined to `x₀` inside `frontierSide s X ∩ O` (`AttackT1.t1_exists_nearby_distinct_frontierSide`, run `007-AttackT1`).
  - Feeding that join into `I4C.exists_half_arcRequest_of_joined` + `I4C.singleHalfOneSite_of_arcRequest` produces a valid `.half (minusSide n)` `k = 1` site `(S, O)` with `closure O ⊆ band R m b₂` for EVERY constant or frontier-contained loop (`AttackT1.t1_frontierSide_loop_satisfies_leaf`, run `007-AttackT1`).

### 2. Band openness & room near top/bottom levels
- **Attack**: Could `band R m b₂` be closed, or could `δ` touch `R.inputs.level m` or `R.inputs.level b₂` so that perturbing `δ` or choosing `O` with `closure O ⊆ band R m b₂` fails?
- **Result**: **PASSES (compiled)**.
  - Verified by `#print Poincare4D.H1.band` (`run=003-AttackT1`):
    `band R a b = {x | R.inputs.level a < R.function x ∧ R.function x < R.inputs.level b}`, which is **strictly open** (`I4C.isOpen_band R m b₂`).
  - Because `δ : Path xS xS` maps compact `unitInterval` continuously into `X ∩ band R m b₂ ∩ sideSet U (minusSide n)`, its image `K := range (Subtype.val ∘ δ)` is **compact** and contained in the open set `band R m b₂`; it can never touch the top or bottom level.
  - Because `W U` is locally compact and Hausdorff (`ActualImprovedCompactEndComponents.actual_locallyCompactSpace`), `exists_open_between_and_isCompact_closure` unconditionally yields an open `O` with `K ⊆ O` and `closure O ⊆ band R m b₂` (`AttackT1.t1_band_open_room`, run `007-AttackT1`).
  - Degenerate band `b₂ ≤ m`: `band R m b₂ = ∅`, so `hState.2.2.1 x₀.property.1 : x₀.val ∈ band R m b₂` is impossible (quantification over `x₀` is empty when `b₂ ≤ m`, matching the fact that `frontier X ≠ ∅` requires `m < b₂`).

### 3. Connectedness of `frontierSide` vs `frontier`, and wild frontier-touching loops `δ`
- **Attack**: Does the leaf have a connected `frontierSide`, and what happens if `δ` enters and leaves `frontierSide` arbitrarily many times (even on a Cantor set)?
- **Result**: **PASSES**.
  - `ConnectedStage2Core R m n X` gives `Subsingleton (ConnectedComponents (frontier X))`, and `Stage2FixedBandState R m n b₂ X` gives `I4ArchFree (minusSide n) X` (`Injective (ccMap (inclFrontierSide (minusSide n) X))`). Together they already imply `Subsingleton (ConnectedComponents (frontierSide (minusSide n) X))` (`I4U.subsingleton_frontierSide_of_conn_archFree`).
  - Moreover, the proof of `I4HomotopicHalfArcLeaf` does not even require `frontierSide` to be globally connected: splitting `x₀` to a nearby `b ≠ x₀` inside a single chart ball of `frontierSide s X ∩ O` connects `b` back to `x₀` by a short local path `β` inside `frontierSide s X ∩ O`.
  - Wild frontier-touching by `δ`: `K := range δ ∩ frontier X` is compact regardless of how often `δ` hits `frontier X`; the compact level collar `hcCompactLevelCollarsTarget_holds` yields a single positive push height `δ_push > 0` and an explicit straight-time homotopy `H(u, t) = if N.ρ (γ t) ≤ N.c + δ_push then C.fflow (γ t, u * (N.c + δ_push - N.ρ (γ t))) else γ t` pushing the interior of `γ` strictly into `interior X ∩ sideSet U s ∩ O` while staying in `X ∩ sideSet U s ∩ O` and fixing endpoints.

### 4. Subtype containment of `δ'` and `(S 0).disk`
- **Attack**: `Path.Homotopic δ δ'` is stated in the subtype `X ∩ band R m b₂ ∩ sideSet U (minusSide n)`. Does `(S 0).disk` actually lie inside that subtype, and is `frontier X ∪ (S 0).disk` compatible with it?
- **Result**: **PASSES (compiled)**.
  - Verified by `#print Poincare4D.H1.Handle.coreSide` (`coreSide X .subtract = interior X ⊆ X`) and `#print Poincare4D.H1.Handle.CoreStratum` (`CoreStratum (.half s) core = core '' coreDom (.half s) k ⊆ sideSet U s`).
  - Compiled in `AttackT1.t1_site_disk_in_subtype` (`run=007-AttackT1`): for EVERY `S : HandleSiteR2 X N .subtract` with `S.placement = .half s`, `S.disk ⊆ O`, and `closure O ⊆ band R m b₂`, we have `S.disk ⊆ X ∩ band R m b₂ ∩ sideSet U s`.
  - Note: `frontier X` itself meets `interiorStratum U` and the opposite face, so `δ'` (which is typed as `Path xS xS` inside `X ∩ band R m b₂ ∩ sideSet U s`) stays in `frontierSide s X ∪ (S 0).disk ⊆ (frontier X ∪ (S 0).disk) ∩ (X ∩ band R m b₂ ∩ sideSet U s)`. Specifically, `δ' = (corePath S 0).trans β` has image in `(S 0).disk ∪ frontierSide s X`, which lies inside BOTH the subtype `X ∩ band R m b₂ ∩ sideSet U s` and `frontier X ∪ (S 0).disk`.

### 5. Consumers `I4Stage2ConnectedHalfPrepLeafR2` & `i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc` (`∀ Res` clauses)
- **Attack**: Could the `∀ Res : HandleResultR2 X N .subtract S O, …` clause in `I4Stage2ConnectedHalfPrepLeafR2` (or in `stepW`) be vacuous because `HandleResultR2` is empty, or could `i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc` lose any hypothesis?
- **Result**: **PASSES (compiled non-vacuity)**.
  - Compiled in `AttackT1.t1_handleResult_nonempty` (`run=007-AttackT1`): for EVERY `S : Fin 1 → HandleSiteR2 X N .subtract` and open `O` with `(S 0).disk ⊆ O`, `handleNeatTargetR2_holds .subtract` inhabits `HandleResultR2 X N .subtract S O` unconditionally. Thus every `∀ Res` quantification for single-handle moves is genuinely non-vacuous.
  - `I4U.i4GeometryWR22_of_homotopic_half_arc` (already accepted under gate `AcceptR17I4R24OneLeaf`) reduces the **EXACT frozen** `I4C.i4GeometryWR22 R` directly to `I4U.I4HomotopicHalfArcLeaf R` with zero extra hypotheses.

---

## Remaining Doubts / Risks Named Honestly
- None regarding the truth of `I4U.I4HomotopicHalfArcLeaf R`.
- Implementation risk for T2: `ARCTransport`'s existing `arcSiteLeaf_holds` erases the homotopy class of `A.path` (Rule 3.4 opaque choice), so T2 must reconstruct the transport + endpoint preparation + connector + assembly steps using the public convex-ball / convex-tube lemmas of `ARCTransport` while keeping the homotopy certificates explicit. Every constituent lemma (`ARC.local_ambient_move`, `ARC.supported_match_endpoint_germs`, `connector_height_tube`, `ARC.connector_middle_avoidance_on`, `Assembly.joined_regular`, `request_straightened_endpoint_charts`) has been inspected and confirmed public in the current environment.
