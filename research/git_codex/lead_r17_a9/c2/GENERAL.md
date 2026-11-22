# GENERAL — Generalization to Arbitrary Low-Nonterminal Trees & B4/B5 R3.2 Port (`GENERAL.md`)

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2` (no proofs; design & audit note for T3).

---

## (a) Per-port collar construction vs. clauses that stop being vacuous on general trees

The canonical R2 stage supplier `Poincare4D.A9Y.smoothStageWithSeamRead Q 2` (`A9YSupplierR2`) and the derived support `joinSupportR2 a = {z : Plane | outerRadius (childCount Q 1 a) ≤ ‖z‖}` (`A9ZSupportR2`) are already defined for **every** `Q : LevelTree` and every port `a : PortIndex Q 1` of either kink sign `b = Q.sign 1 a.1 a.2 ∈ {false, true}`.

### Already 100% per-port (carries over verbatim to any low-nonterminal `Q` with multiple ports of both signs)

Every module from `A9ZSupportR2` through `A9ZCollarTorus` (except the single unary wrapper `collarCore_normalCrossings` in `A9ZCollarInjective`) is parametric in arbitrary `Q : LevelTree`, `S : SmoothStage Q 2`, `hSeam : SeamRead S`, and `a : PortIndex Q 1`, with **no** unary-port, unary-kink, or fixed-sign hypothesis:

- **Support & smooth profiles** (`A9ZSupportR2`, `A9ZProfilesR2`, `A9ZLocalArcMath`, `A9ZConeMath`, `A9ZLocalArcRank`): depend only on `b : Bool`, `r = outerRadius (childCount Q 1 a)`, and `D₀`.
- **Per-port parameters, track, core & properness** (`A9ZCollarCoreDef`–`A9ZCollarCore`): `collarPortParams S hSeam a` extracts the seam readout at `portSeamIdx a` and builds `collarTrack`, `collarCore`, `collarTrack_proper`, `collarCore_proper`, `collarTrack_zero`, `collarTrack_one`, and `collarTrack_fixed` (for `joinSupportR2 a`).
- **Seam crossing, regularity & off-boundary** (`A9ZCollarSeam`, `A9ZCollarRegularCore`, `A9ZCollarRegular`): `collarCore_eq_seamGamma`, `collarCore_off_boundary`, and `collarCoreImmersion` in `standardCharts Plane` work uniformly for every port and both signs; the oriented root atlas `orientedStageInteriorAtlas S ref` needs only one reference port `a₀ : PortIndex Q 1` (guaranteed by `LowNonterminal Q 2`).
- **Exterior injectivity & transverse single torus meeting** (`A9ZCollarInjective`, `A9ZCollarTorusUnique`, `A9ZCollarTorus`): `collarCore_noExteriorDoublePoints`, `torus_contact_params`, `collarCore_torus_unique`, and `collarCore_transverseSingle` (against `joinedTorusImmersion`) are completely per-port.

### Clauses of `Row3GeometryR32` that stop being vacuous (or unary) on general low-nonterminal trees

In `unaryCollarGeometryR2` (`A9ZInhabitantsR2`), exactly **four** fields rely on `hport : ∀ a, a = a₀` or `hk : ∀ j, j = k₀`:

1. **`core_disjoint : ∀ a b, a ≠ b → Disjoint (range (core a)) (range (core b))`** — vacuous on unary pins; **non-vacuous** when `|PortIndex Q 1| ≥ 2`.
   - Strict child disks (`‖z‖ < r_a`) lie in distinct depth-2 child blocks `(Q.children 1).symm a ≠ (Q.children 1).symm b` (disjoint by `SmoothStageLead.nodeBlock_eq_of_interior`).
   - Exterior cylinders (`‖z‖ ≥ r_a`) lie in depth-1 parent blocks `a.1`, `b.1`. Distinct parent vertices `a.1 ≠ b.1` separate by `nodeBlock_eq_of_interior` (plus seam disjointness at `u = 1`). The new geometric check is **sibling ports on the same level-1 block (`a.1 = b.1`, `a.2 ≠ b.2`)**: in `A9ZCollarCoreDef`, `localPiece` uses `localInclusion _ a.2`, `outsidePiece` uses `translatedOutside a.2` (shifted by `blockCenter a.2 = 4 * a.2.val`), and `conePiece` uses `cdisk _ (a.2, j)` on `cReg (a.2, j)`. All three are already spatially separated across `a.2 ≠ b.2`, so `core_disjoint` needs only a sibling-port disjointness lemma in one `FiniteKinkPlumbing` block.
2. **`other_core : ∀ a b, a ≠ b → Disjoint (range (torus a)) (range (core b))`** — vacuous on unary pins; **non-vacuous** when `|PortIndex Q 1| ≥ 2`.
   - `torus a` sits strictly inside `localInclusion _ a.2` of block `a.1` (`‖v.1‖ = witnessedRadius * normalRadius < portRadius`, `‖v.2‖ = faceRadius < portRadius`). For `b ≠ a`: `core b` on `‖z‖ < r_b` is in depth-2 block `(Q.children 1).symm b`; on `‖z‖ ≥ r_b` with `b.1 ≠ a.1`, it is in a different depth-1 block; with `b.1 = a.1` and `b.2 ≠ a.2`, `localPiece` and `conePiece` target `localInclusion _ b.2` or `outsideInclusion`, and `outsidePiece` targets `outsideInclusion` — all disjoint from the interior of `localInclusion _ a.2` (by `cell_ne_lower` and disjointness of distinct local cells).
3. **`crossings : ∀ a, NormalCrossings (core_immersion a)`** — non-vacuous already, but `collarCore_normalCrossings` (`A9ZCollarInjective`) currently hardcodes `count := 1` via `hk : ∀ j, j = k`.
   - All ingredients are already general for `n_a := childCount Q 1 a`: `collarCore_noExteriorDoublePoints`, `childDisk_coincidence_classification` (listing `{center (j, false), center (j, true)}` for every `j : Fin n_a`), and `joinedCore_child_crossing_det S C hC hcover a j`. Generalizing requires only replacing `count := 1` with `count := childCount Q 1 a` and `Subsingleton.elim` in `simple` with injectivity of `center`.
4. **`core_based : ∀ a, BasedSurface (core a) base`** — currently uses `base := collarCore a₀ 0` and `Path.refl _` via `hport a`.
   - For multiple ports, `core a 0` lies in the child block of `a` while `base` is shared across all `a`. Supplying `core_based a` requires connecting `base` to each `collarCore a 0` by a path in `Complement Q` (path-connectedness of `Complement Q`, or explicit paths through the root/level-1 handles).

---

## (b) Porting B4/B5 from R3 (`Row3Geometry`) to R3.2 (`Row3GeometryR32`): the three old uses of `E.core_image`

In `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3`, the old R3 record field `E.core_image : Subtype.val '' range (E.core a) = extendedCoreSet Q a` is used in exactly three modules:

| Old R3 site | What `E.core_image` proved | Replacement in `Row3GeometryR32` and our `A9Z*` construction |
|---|---|---|
| `R3CB4Initial.lean:98` (`B4Configuration.original`) | `core_off_boundary` and `core_disjoint` (via `extendedCoreSet_off_physicalBoundary` and `extendedCoreSet_pairwiseDisjoint`). | **Directly replaced by frozen record fields** `E.core_off_boundary` and `E.core_disjoint` (`A9XStatementsR32.lean:28–29`), supplied by `CollarPortParams.collarCore_off_boundary` (`A9ZCollarRegular`) and `unaryCollarGeometryR2.core_disjoint` (`A9ZInhabitantsR2`; sibling-port lemma for general trees). |
| `R3CB4InitialCrossings.lean:140` (`originalCore_not_injective` → `originalCore_crossing_count_positive`) | `range (initialKinkDisk Q a k b) ⊆ Subtype.val '' range (E.core a)`, forcing `¬ Injective (E.core a)` and `0 < N.count`. | **In abstract `Row3GeometryR32 Q S B` (unconstrained `B`): nothing replaces it yet** (neither `B` nor `E.crossings` forbids `B` from moving the child disk or having `count = 0`). **On `B = joinSupportR2` (or any `B` disjoint from `{‖z‖ < r_a}`):** replaced by `E.core_track_fixed` + `E.core_track_one` (which keep `{‖z‖ < r_a}` equal to `actualExtendedCore Q a`), and in our construction directly by `CollarPortParams.collarCore_disk` (`A9ZCollarCore`) and `collarCore_normalCrossings` (`A9ZCollarInjective`, giving `count = 1 > 0`). |
| `R3CB5LowerGerm.lean:125, 133, 177` (`spine_agrees_near_lower`, `spine_subset_original_union_footprint`, hence `spine_isCompact`) | Exact set equality `M.spine ∩ U = lowerSpine D 2 ∩ U` on an open neighborhood `U` of `lowerSpine D 1`, plus `M.spine ⊆ lowerSpine D 2 ∪ M.trackFootprint`. | **Nothing replaces it yet for literal equality against `lowerSpine D 2`.** Because `joinSupportR2` (like cont5's `joinSupport`) is non-compact and `collarCore` keeps positive collar depth `D(u) = Dmax > 0` as `u → 0` (`‖z‖ → ∞`), `range (E.core a)` stays displaced from the literal `D = 0` cylinder arbitrarily close to `lowerSpine D 1`. What **does** replace `E.core_image` for closedness/compactness and B4-move localization relative to the smoothed initial spine `E.spine := lowerSpine D 1 ∪ ⋃ a, Subtype.val '' range (E.core a)` is `E.core_proper` + `E.core_off_boundary`, together with the proper homotopy `E.core_track` (`E.core_track_proper`, `E.core_track_zero`, `E.core_track_one`) connecting `lowerSpine D 2` to `E.spine` rel `lowerSpine D 1`. Thus the B5 port must either (i) target `E.spine` and compose with `E.core_track`, or (ii) introduce a compact-support bend tapering `D(u) → 0` near `u = 0`. |
