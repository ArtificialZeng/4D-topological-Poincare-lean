# TRUTH.md — LEAD-R18-E (H2 row B1 on layout R2)

Date: 2026-11-25. Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_h2_b1_n`.

## 0. Elaboration of the frozen statements

Compiled probe `dev/probe/runs/002-InspectDefs` (exit 0) verified that T1 (`b1_on_jointR2`) and graded clauses (a)–(d) elaborate literally as written in the variable context of `H2NA2R2` with zero modifications or added hypotheses.

## 1. Clause-by-clause truth verdicts on `jointLayoutR2 O B X`

| Clause | Statement on `jointLayoutR2 O B X` | Mathematical Truth | Formal Status in Scope |
|---|---|---|---|
| (d) `b1_on_jointR2_of` | Reduction of T1 to `(hf, hy, hq)` on canonical windows | **TRUE** | **PROVED** (`H2PReduction`, `build/H2PReduction-001.json`) |
| (a) `faceMaps_on_jointR2` | `∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))` | **TRUE** (including `i = 0`) | **PROVED** (`H2PCornerRetract` + `H2PFaceMaps`, `build/H2PFaceMaps-001.json`) |
| (b) `yplus_pi1Data_on_jointR2` | `∀ O B X i, Pi1Data ((jointLayoutR2 O B X).Yplus i)` | **FALSE** (conjectured/unproved refutation; WIP in `dev/refutation_wip/`) | **NOT BUILT** (refutation incomplete at time box; 5/13 refutation modules built) |
| (c) `qplus_pi1Data_on_jointR2` | `∀ O B X i, Pi1Data ((jointLayoutR2 O B X).Qplus i)` | **FALSE** (same obstruction as (b)) | **NOT BUILT** |
| T1 `b1_on_jointR2` | `∀ O B X, ∃ I, B1TargetR2 (jointLayoutR2 O B X) I` | **FALSE** (because `B1TargetR2` requires both `Pi1Data (Yplus i)` and `Pi1Data (Qplus i)`) | **REDUCED** to (b) + (c) via `b1_on_jointR2_of` + `faceMaps_on_jointR2` |

## 2. Why (a) and (d) survive (including `i = 0`)

- **(d)**: `B1X.b1_iff_marked_groups` and `B1X.raw_Y_groups` are proved for general layouts and `E1SelectionR2` windows. Since `canonical_selection O` gives `E1SelectionR2 (canonicalWindows O)`, `b1_on_jointR2_of` closes unconditionally.
- **(a)**: On R2, `(jointLayoutR2 O B X).Yplus i = disjointTriadUnion (yChamber O i) (ySlabMarksOf (designedFitR2 O) i) hd`, where `yChamber O i = markImage (rawMotionAt O i) (ySpec O i).rawMarking`. The push `(jointPushR2 O B X i).Ymap` is `(rawMotionAt O i).finish ∘ smoothTrack O i (1, ·)`.
  - At `i = 0`, `cutIndex O 0 (ySpec O 0).lowerCut = 0`, so `(ySpec O 0).highBand = emptySideBand` and `(ySpec O 0).highBand.crop = ∅`. The upper raw face maps directly into `(ySpec O 0).upperFace` (no crop band to retract), while the lower face maps into `lowerFace ∪ lowBand.mark.side`.
  - For all `i : ℕ`, collapsing `lowBand` onto `t = 0` and `highBand` onto `t = 1` along `side_chart` (`productBandCornerRetraction`), transporting via `rawMotionAt_homeo O i`, and extending by the identity on the disjoint compact summand `ySlabMarksOf` yields canonical `CornerRetractionR2`s and `SlabFaceMapsR2` at every `i : ℕ`.

## 3. Why (b), (c), and T1 are mathematically FALSE on R2 as frozen

### 3.1 Primary obstruction (π₀ / `Pi1Data.lower_meets` fails at every `i : ℕ`)

`AnchoredOutput seed` (= `H1.H1Output (anchoredOriginalRealization seed)`) constrains each tail `T n` ONLY by:
1. `BandProvenance R T` (agrees with `originalTail R (src n)` outside `band R (lo n) (hi n)`),
2. `NeatFrontier U (T n)` (regular defining function) and `SmoothFourPiece U (frontier (T n))`,
3. `Inv1` (no compact component), `Inv2` (`π₀(T n ∩ end) ≅ π₀(T n)`), `Inv3` (`RelativePi1Zero`), `Inv4` (`H₂(T n, ∂T n ∪ (T n ∩ end_n)) = 0`), `Inv5` (`π₁(frontier (T n)) = 0`).

Given ANY `O : AnchoredOutput seed`:
1. Take a parity-preserving shifted subsequence `idx n = 3 * n + 2 * K0` (`idx n % 2 = n % 2`) where `K0 = R.exhaustion.find p0 + 1`.
2. In the open shell `H1.band R (hi (idx n)) (lo (idx n + 1)) \ cylinderBoundary U` (nonempty by connectedness + noncompactness of `W U`), pick a smooth interior Euclidean 5-ball `B_n : ShellChartBall U` with double-radius collar (`H2PPunchBall.ShellChartBall.exists_in_open`, **PROVED**).
3. Punch out its open interior: `T' 0 = univ`, `T' n = T (idx n) \ B_n.openBall` (`n > 0`), with widened provenance band `(lo (idx n), hi (idx n + 1))`.
4. All H1 axioms are preserved:
   - `NeatFrontier` (`H2PPunchNeat.ShellChartBall.neatPuncture`, **PROVED**),
   - `Inv5`: `frontier (T' n) = frontier (T (idx n)) ⊔ B_n.sphere` and `S⁴` is simply connected (`H2PSphereSC.unitSphereE5_simplyConnected`, **PROVED**; `Inv5` WIP in `dev/refutation_wip/H2PPunchInv5.lean`),
   - `Inv1` / `Inv2`: deleting an interior open 5-ball from a connected 5-manifold component does not disconnect it (`S⁴` is path-connected; WIP in `dev/refutation_wip/H2PPunchInv1.lean`, `H2PPunchInv2.lean`),
   - `Inv3`: any homotopy `I² → T (idx n)` can be perturbed inside `B_n.openBall` by a bilinear grid map (`H2PGridAvoid.exists_grid_approx_avoid`, **PROVED**) to miss an interior point `q₀`, then radially retracted (`H2PRadialRetract.ballRadialRetract`, **PROVED**) onto `B_n.sphere` (WIP in `dev/refutation_wip/H2PPunchInv3.lean`),
   - `Inv4`: radial deformation equivalence + closed excision (`H_2(A \ B.openBall, E ∪ S⁴) ≅ H_2(A, E ∪ D⁵)`) + long exact sequence comparing `(A, E)` and `(A, E ∪ D⁵)` via `H_1(D⁵) = 0` (WIP in `dev/refutation_wip/H2PPunchInv4Excision.lean`, `H2PPunchInv4.lean`).
5. For the resulting `O' : AnchoredOutput seed` and ANY `B, X` and ANY `i : ℕ` (including `i = 0`):
   - With `m = (canonicalWindows O').middle i > 0`, `B_m.ball = B_m.outerOpen ∩ w.Y i` is a nonempty clopen subset of `w.Y i`, completely disjoint from `frontier (tail' (first i)) ∪ cylinderBoundary U`.
   - Under the closed embedding `(jointPushR2 O' B X i).embedding 1`, its image is a nonempty clopen subset of `((jointLayoutR2 O' B X).Yplus i).carrier` completely disjoint from `((jointLayoutR2 O' B X).Yplus i).lower` (and from `ySlabMarksOf`).
   - Hence `Pi1Data.lower_meets` FAILS for `(jointLayoutR2 O' B X).Yplus i` at every `i : ℕ` (and identically for `Qplus i` using `f = w.finish i > 0`).

### 3.2 Secondary geometric obstruction (π₁ / `Pi1Iso` even without interior 5-ball cavities)

On `jointLayoutR2`, `ySlabMarksOf` and `qSlabMarksOf` are **disjoint** from `yChamber` and `qChamber` (`image_off_slabsOf`). Thus `Pi1Data (Yplus i)` requires `Pi1Data (yChamber O i)` on the pushed raw chamber alone (without any 2-handles or slabs attached to kill loops). Even if H1 ruled out interior 5-ball cavities, a 5-ball `K ≅ D⁵ ⊂ W U` meeting `bottomFace` in `S¹ × D³` and `topFace` in `D⁴` satisfies `Inv1`–`Inv5` (since `∂T_1 ≅ D⁴ \ int(S¹ × D³)` is simply connected by codimension 3), while `w.Ylower 0` contains `S¹ × D³` with `π₁ = ℤ ≠ 0` inside simply connected `w.Y 0`, violating `Pi1Iso` in `Pi1Data (Yplus 0)`.

### 3.3 Why the obstruction is NOT universal in `O`

On the standard Euclidean model `T_n = {‖x‖ ≥ n}` in `ℝ⁴ × [0, 1]`, both `yChamber` and `qChamber` DO satisfy `Pi1Data` at every `i`. Thus `(b)` and `(c)` fail because `H1Output` (`ImprovedEnds`) + `jointLayoutR2` do not forbid interior cavities or non-simply-connected complementary faces.

## 4. What consumes `Pi1Data` and what repaired statement would be true

- **Consumers**: `Poincare4D.B2S.StandaloneR3b` (`B2CStatementsR3b.lean`): `B2S3R3b` (0-handle cancellation), `B2S6R3b` (1-handle trading), `B2S8R3b` (dual 4-/5-handle cancellation), and `B2R3b` all directly consume `Pi1Data Z` for both `Yplus i` and `Qplus i`. On the punched `O'`, the isolated 5-ball component has an uncancellable 0-handle and 5-handle, so `B2R3b` genuinely cannot hold on `Yplus i` or `Qplus i`.
- **Repaired statement options (lead decision)**:
  1. **Strengthen H1 (`H1Output` / `ImprovedEnds`)** to include the complementary-shell connectivity/π₁ properties actually needed on the raw windows: every component of `T n \ int (T m)` meets both faces, and `Ylower`, `Yupper`, `Qlower`, `Qupper` induce π₁-isomorphisms into `Y` and `Q` (or at least for the windows selected by `canonicalWindows O`).
  2. **Alternatively, revise `jointLayoutR2` + H1**: forbid interior compact components of `T n \ int (T m)` disjoint from `cylinderBoundary U` in H1, AND attach the slabs in R3 (instead of disjoint union) if the π₁-control is meant to come from Freedman's Diagram 10.7 slab attachment rather than raw chambers alone.
