# CHAIN — H1 Improvement 4 to `i4GeometryWR21 R`

Frozen target (`claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:177`):
```lean
def i4GeometryWR21 (R : OriginalRealization U) : Prop :=
  improvementGeometryIf R 3 (fun n X => ComponentsMeetFrontier U (minusSide n) X)
    (seqProg (stepW i4Allowed))
```
Unfolded:
```lean
∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
  InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
  X ⊆ {x | R.inputs.level (m + d) < R.function x} →
  ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
    ∃ b, h ≤ b ∧ seqProg (stepW i4Allowed) (band R m b) X N (fun Y _ => InvUpTo 4 n Y)
```
where `i4Allowed m _ k := m = .subtract ∧ k = 2`, and `Inv4 n Y := Subsingleton (integralRelativeHomology 2 (minusBoundary n Y))` with
```lean
def minusBoundary (n : ℕ) (A : Set (W U)) : Set A :=
  {x : A | x.val ∈ frontier A ∪ (A ∩ sideSet U (minusSide n))}
```

---

## 1. Shared definitions (definitional only, in `I4CStatements.lean`, namespace `Poincare4D.H1.Handle.I4C`)

- `minusBoundary (n : ℕ) (A : Set (W U)) : Set A := {x : A | x.val ∈ frontier A ∪ (A ∩ sideSet U (minusSide n))}`
- `compactCompl (A : Set (W U)) : Set (W U) := closure Aᶜ`
- `complMinus (n : ℕ) (A : Set (W U)) : Set (W U) := compactCompl A ∪ sideSet U (minusSide n)`
- `compactMinusSide (n : ℕ) (A : Set (W U)) : Set (compactCompl A) := {x : compactCompl A | x.val ∈ sideSet U (minusSide n)}`
- `complMinusSide (n : ℕ) (A : Set (W U)) : Set (complMinus n A) := {x : complMinus n A | x.val ∈ sideSet U (minusSide n)}`
- `traceMinus (n : ℕ) (X Y : Set (W U)) : Set X := {x : X | x.val ∈ (X \ interior Y) ∪ (X ∩ sideSet U (minusSide n))}`
- `traceMinusSub (n : ℕ) (X Y : Set (W U)) : Set (traceMinus n X Y) := {x : traceMinus n X Y | x.val.val ∈ frontier X ∪ (X ∩ sideSet U (minusSide n))}`

---

## 2. Complete chain of statements between proved inputs and `i4GeometryWR21 R`

Size classes: `S < 100`, `M 100–400`, `L 400–1500`, `XL > 1500` lines.

| # | Name (in `I4C`) | Exact proposed Lean statement | Clause of `i4GeometryWR21 R` fed | Size | Status / Risk |
|---|---|---|---|---|---|
| 1 | `I4CollarExcisionTail U` | `∀ (n k : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsCompact (compactCompl X) → Function.Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion X) (mapsTo_minusBoundary_complMinus n X))` | I4a (`H_2(X, ∂⁻ X) ≅ H_2(W, K_X ∪ V_s)`) | M | **PROVABLE UNCONDITIONALLY** (via `hcCompactLevelCollarsTarget_holds` + collar homotopy `H` + `SingularPair.excision` + 5-lemma) |
| 2 | `I4CollarExcisionCompact U` | `∀ (n k : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsCompact (compactCompl X) → Function.Bijective (integralRelativeHomologyMap k (inclCompactToComplMinus n X) (mapsTo_compactMinusSide_complMinusSide n X))` | I4a (`H_1(K_X, K_X ∩ V_s) ≅ H_1(K_X ∪ V_s, V_s)`) | M | **PROVABLE UNCONDITIONALLY** (same collar homotopy `H` + `SingularPair.excision` on `K_X ∪ V_s`) |
| 3 | `I4TripleCommensurability R` | `∀ (n k : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsCompact (compactCompl X) → Nonempty (integralRelativeHomology (k + 1) (complMinus n X) ≃ₗ[ℤ] integralRelativeHomology k (complMinusSide n X))` | I4a (Freedman p. 442 triple `V_s ⊆ K_X ∪ V_s ⊆ W`, using `H_*(W, V_s) = 0`) | M | **PROVABLE UNCONDITIONALLY** (general triple LES `I4CTriple` + `R.bottom_deformation` / `R.top_deformation`) |
| 4 | `I4CompactH1FG U` | `∀ (X : Set (W U)) (N : NeatFrontier U X), IsCompact (compactCompl X) → Module.Finite ℤ (integralSingularHomology 1 (compactCompl X))` | I4a (`H_1(K_X; ℤ)` f.g. feeds pair LES `H_1(K_X) → H_1(K_X, K_X ∩ V_s) → H_0(K_X ∩ V_s)`) | L | OPEN (no `Module.Finite ℤ` compact-manifold homology theorem exists in tree; see §3) |
| 5 | `I4CompactSideH0FG U` | `∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsCompact (compactCompl X) → Module.Finite ℤ (integralSingularHomology 0 (compactMinusSide n X))` | I4a (`H_0(K_X ∩ V_s; ℤ)` f.g. feeds pair LES; compact smooth 4-manifold with boundary has finitely many path components) | S–M | **PROVABLE UNCONDITIONALLY** (regularity on `V_s` gives local path-connectedness of `K_X ∩ V_s` → finite `π_0` → `Module.Finite ℤ` on `H_0`) |
| — | *(Derived in `I4CReduction`)* `finiteGenH2_of_leaves` | `(1) ∧ (2) ∧ (3) ∧ (4) ∧ (5) → ∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsCompact (compactCompl X) → Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X))` | I4a complete: `H_2(X, ∂⁻_n X; ℤ)` is finitely generated over `ℤ` | S | **PROVED IN T2** (uses `IsNoetherianRing ℤ`, pair LES `integralRelative_exact_relative`, linear equivs from (1)–(3)) |
| 6 | `I4SubtractionExcision U` | `∀ (n k : ℕ) (X Y : Set (W U)) (NX : NeatFrontier U X) (NY : NeatFrontier U Y), Y ⊆ X → IsCompact (frontier Y) → Function.Bijective (integralRelativeHomologyMap k (inclSub Y X hYX) (mapsTo_minusBoundary_traceMinus n X Y hYX))` | I4c (`H_2(Y, ∂⁻_n Y) ≅ H_2(X, trace ∪ ∂⁻_n X)`) AND obstruction persistence | M | **PROVABLE UNCONDITIONALLY** (same collar homotopy `H` around `frontier Y` using `hcCompactLevelCollarsTarget_holds` for `NY`) |
| 7 | `I4TraceH1Zero U` | `∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract), (∀ i, (S i).k = 2) → Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) → ∀ (O : Set (W U)) (Res : HandleResultR2 X N .subtract S O), Subsingleton (integralRelativeHomology 1 (traceMinusSub n X Res.tail))` | I4c (triple LES `(X, trace ∪ ∂⁻ X, ∂⁻ X)`: killing `im(H_2(X, ∂⁻ X) → H_2(X, trace ∪ ∂⁻ X))` forces `H_2(X, trace ∪ ∂⁻ X) = 0`) | M–L | OPEN (follows from `Res.retract_core` + excision of pairwise disjoint 2-disks `(D^2, S^1)` rel boundary, where `H_1(D^2, S^1) = 0`) |
| 8 | `I4GeneratorBatch R` | `∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X → X ⊆ {x | R.inputs.level (m + d) < R.function x} → ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X → Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X)) → ∃ b, h ≤ b ∧ ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract), (∀ i, (S i).k = 2) ∧ Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧ ∃ O, IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b ∧ ∀ Res : HandleResultR2 X N .subtract S O, integralRelativeHomologyMap 2 (ContinuousMap.id X) (subset_minusBoundary_traceMinus n X Res.tail Res.nested) = 0` | I4b: feeds `d`, `b`, `h ≤ b`, `seqProg`/`stepW` (`L = 1`), `i4Allowed`, and zero-map into `Inv4 n Res.tail` | XL | **RISKIEST / REFUTED AS FROZEN** (see §4: clopen interior frontier obstruction `Ψ(X, C) ≠ 0` refutes both `I4GeneratorBatch R` and `i4GeometryWR21 R` for arbitrary `X` without `FrontierComponentsMeetSide` or `k = 1` handles) |
| 9 | `I4PreservesInv123 R` | `∀ (m n b : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 3 n X → ∀ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract), (∀ i, (S i).k = 2) → Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) → ∀ (O : Set (W U)), IsOpen O → O ⊆ band R m b → ∀ Res : HandleResultR2 X N .subtract S O, InvUpTo 3 n Res.tail` | I4d: feeds `Inv1`, `Inv2`, `Inv3` clauses of `InvUpTo 4 n Res.tail` (from `Res.retract_cocore` with 3-disk cocores `(D^3, S^2)` + `Res.outside`) | M–L | OPEN (splits cleanly into `Inv1` from `π_0` bijection + compact `trace`, `Inv2` from `S^2` path-connected, `Inv3` from `π_1(S^2) = 0` + van Kampen) |

### Assembly theorem (`I4CReduction.lean`, T2):
`i4GeometryWR21_of_leaves`: `(1) ∧ (2) ∧ (3) ∧ (4) ∧ (5) ∧ (6) ∧ (7) ∧ (8) ∧ (9) → i4GeometryWR21 R`.
- Uses `I4CTriple` (unconditional triple LES for `integralRelativeHomology`) inside the proof to:
  1. assemble `finiteGenH2_of_leaves` from (1)–(5), and
  2. prove `Inv4 n Res.tail` from (6), (7), and the zero-map conclusion of (8) via the triple `(X, traceMinus n X Res.tail, minusBoundary n X)`.

---

## 3. Homological library inventory (verified in tree / Mathlib)

Base path `DG := /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry`.

| Homological fact | Needed where | Exact library theorem (file + name) or `NONE` | Notes |
|---|---|---|---|
| **Open excision** (`A, B` open, `A ∪ B = univ`) for `integralRelativeHomology` | I4a / I4c | `DG/External/CanonicalTopology/Topology/Homology/OpenExcision.lean`: `DifferentialGeometry.Topology.integralRelativeOpenExcisionIso` (and `integralRelativeChainMap_openExcision`) | Exact type on `integralRelativeHomology`; requires BOTH `A` and `B` open. |
| **Interior-cover excision** (`interior U ∪ interior V = univ`) | I4-CE1, I4-CE2, I4-CE3 (`V_s` is closed, not open!) | `DG/Topology/Homology/Relative/SingularExcision.lean`: `DifferentialGeometry.Topology.SingularPair.excision`, `excisionIso`, `excisionClosedIso` | Proved on `SingularPair.relativeHomology integerCoefficients`; bridged to `integralRelativeHomology` by a ~25-line canonical cokernel iso (`I4CBridge.lean`). |
| **Pair long exact sequence** (`H_{n+1}(X,A) → H_n(A) → H_n(X) → H_n(X,A)`) | I4a (compact pair LES), I4-TR, obstruction naturality | `DG/External/CanonicalTopology/Topology/Homology/Relative.lean`: `integralRelativeChainSequence_shortExact`, `integralRelative_exact_absolute`, `integralRelative_exact_relative`, `integralRelative_exact_subspace`; naturality in `RelativeMaps.lean`: `integralAbsoluteToRelative_natural`, `integralRelativeConnecting_natural`. Underlying Mathlib engine: `Mathlib.Algebra.Homology.HomologySequence` (`ShortComplex.ShortExact.homology_exact₁/₂/₃`, `δ`, `δ_naturality`). | Directly on `integralRelativeHomology`. |
| **Homotopy invariance / Five-lemma for relative homology** | I4-CE1/2/3 (collar buffer retractions), I4-TR (`H_*(W, V_s) = 0`) | `DG/External/CanonicalTopology/Topology/Homology/RelativeComparison.lean`: `integralRelativeHomologyMap_bijective_of_absolute_and_subspace`; `Homotopy.lean`: `integralSingularHomologyMap_homotopic`, `integralSingularHomologyHomotopyEquiv`; `DG/Topology/Homology/Relative/HomotopyInvariance.lean`: `SingularPair.relativeHomologyIsoOfHomotopyEquivInclusion`; `PairVanishing.lean`: `isHomotopyEquivInclusion.relHomologyVanishes`. | Directly on `integralRelativeHomology` (and `SingularPair`). |
| **Triple long exact sequence** (`A ⊆ B ⊆ X`: `H_{n+1}(X,B) → H_n(B,A) → H_n(X,A) → H_n(X,B)`) | I4-TR (`V_s ⊆ K_X ∪ V_s ⊆ W`), I4c (`∂⁻ X ⊆ trace ∪ ∂⁻ X ⊆ X`) | **`NONE`** (not pre-packaged in `DG` or Mathlib). | Pure ~60-line abelian-category proof from the third isomorphism theorem (`ShortComplex.ShortExact` on `0 → integralRelativeChains (A in B) → integralRelativeChains A → integralRelativeChains B → 0` + Mathlib `ShortComplex.ShortExact.homology_exact₁/₂/₃`). Proved unconditionally in `I4CTriple.lean`. |
| **Relative Mayer-Vietoris** (`A, B` open) | Optional (compact `H_1` FG via good covers) | `DG/External/CanonicalTopology/Topology/Homology/RelativeMayerVietoris.lean`: `exists_relative_homology_inter_class`, `exists_unique_relative_homology_inter_class`; also `DG/Topology/Homology/MayerVietoris.lean` (`MayerVietorisExactness.lean`). | Exists in tree. |
| **Clopen coproduct splitting** (`H_k(A ⊔ B) ≅ H_k(A) ⊕ H_k(B)`) | Obstruction map `Ψ(X, C)` projection `p_C : H_1(∂⁻ X) → H_1(C)` | `DG/Topology/Homology/Coproduct.lean` (and Mathlib `Functor.map_coprod` / `PreservesColimits` on `singularChainComplexFunctor`; or direct retraction onto clopen summand via `A ⊔ B → A ⊔ PUnit`!). | Note: for a clopen subset `C ⊆ Z`, projection `p_C : H_1(Z) → H_1(C)` does NOT even need coproduct preservation if `C` is nonempty — wait, `Z → C ⊕ PUnit` (sending `Z \ C` to a single point `*`) has `H_1(PUnit) = 0`, or direct chain-level restriction `C_1(Z) = C_1(C) ⊕ C_1(Z \ C)` since Δ^1 is connected! |
| **Absolute Hurewicz** (`π_1 → H_1`, `π_2 → H_2`, `π_3 → H_3`) | I4a (`H_1` from `π_1`) | `DG/Topology/Homology/HurewiczOne.lean`: `hurewiczOne`, `hurewiczOne_surjective`; `HurewiczTwo.lean`: `bijective_sphereHurewicz_two`; `HurewiczLowDegrees.lean`: `hurewicz_two_isomorphism`, `hurewicz_three_isomorphism`. | Absolute only (`[PathConnectedSpace X]` / `[SimplyConnectedSpace X]`). |
| **Relative Hurewicz** (`π_2(X, A) → H_2(X, A)` under `π_1(X, A) = 0`) | I4b (representing `H_2(X, ∂⁻ X)` by 2-disks) | **`NONE`** (neither in `DG` nor in Mathlib). | And note §4: for `(X, ∂⁻_n X)` with isolated interior frontier components, `π_1(X, ∂⁻_n X)` is NOT even zero, so relative Hurewicz does not apply without `FrontierComponentsMeetSide`! |
| **Finite generation over `ℤ`** (`Module.Finite ℤ`) of `H_k` of compact manifolds / compact pairs | I4a (`Module.Finite ℤ (H_1(K_X))`, `H_0(K_X ∩ V_s)`) | **`NONE`** for `k ≥ 1` over `ℤ` (`DG/Topology/Homology/ClosedManifold.lean`: `finiteHomologyType_of_compact_boundaryless_manifold`, `Manifold.lean`: `finiteHomologyType_of_compact_manifold_withBoundary`, `Relative/ManifoldBoundary.lean`: `finiteHomologyType_relative_boundary_subset` all require `[Field K]` and give `FiniteDimensional K`, NOT `Module.Finite ℤ`!). Over `ℤ`, Mathlib provides `IsNoetherianRing ℤ` (`Int.instIsNoetherianRing`) and `Module.Finite.of_surjective` / exact-sequence closure of `Module.Finite ℤ` (`Submodule.fg_of_fg_map_of_fg_inf_ker` / Noetherian exact-sequence lemma). For `k = 0`: `DG/External/.../Integral.lean`: `integralSingularHomologyZeroEquiv` (`H_0(X) ≃ₗ[ℤ] ℤ` for path-connected `X`), Mathlib `Mathlib.AlgebraicTopology.SingularHomology.HomologyZero`. | Because of the degree shift `H_2(X, ∂⁻ X) ≅ H_1(K_X, K_X ∩ V_s)`, I4a only needs `Module.Finite ℤ` for `H_1(K_X)` and `H_0(K_X ∩ V_s)` — NOT general `H_k`! |

---

## 4. Exact obstruction analysis for frozen `i4GeometryWR21 R`

- **Offending clauses**:
  1. `H1HandleTargetR21.lean:177–179`: `i4GeometryWR21 R` only puts `ComponentsMeetFrontier U (minusSide n) X` (`∀ x ∈ X ∩ V_s`, its component in `X ∩ V_s` meets `frontier X`) as the extra hypothesis `C n X`. It does **not** require the converse (`FrontierComponentsMeetSide`: every component of `frontier X` meets `X ∩ V_s`, or `H_1(X, ∂⁻_n X) = 0`).
  2. `H1HandleTargetR2.lean:214`: `i4Allowed m _ k := m = .subtract ∧ k = 2` forbids subtracted 1-handles (`k = 1`), which would otherwise connect isolated interior components of `frontier X` to `X ∩ V_s` (while preserving `Inv1–3`, since a subtracted 1-handle has 4-disk cocore `(D^4, S^3)`).
- **Compiled obstruction theorem (T3, `I4CObstruction.lean`)**:
  For ANY `R : OriginalRealization U`, ANY `m, n, b` (`n > 0`), ANY neat closed `X` containing `{R.inputs.level b ≤ R.function}`, and ANY clopen `C ⊆ frontier X` with `C ⊆ interiorStratum U`:
  if `∃ x : integralRelativeHomology 2 (minusBoundary n X), clopenObstructionMap n X C x ≠ 0` (in `integralSingularHomology 1 X`), then
  `¬ seqProg (stepW i4Allowed) (band R m b) X N (fun Y _ => InvUpTo 4 n Y)`.
- **Minimal repair options for the lead**:
  - **Option 1 (minimal, matches Freedman/Siebenmann)**: allow `k = 1` subtracted handles in `i4Allowed` (`m = .subtract ∧ (k = 1 ∨ k = 2)`). Subtracting finitely many interior 1-handles connecting each isolated component of `frontier X` to the main frontier component meeting `V_s` preserves `Inv1–3` (cocores are `(D^4, S^3)`) and establishes `π_0(X ∩ V_s) ↠ π_0(∂⁻_n X)` (hence `π_1(X, ∂⁻_n X) = 0`), after which relative Hurewicz applies.
  - **Option 2 (strengthen `C n X`)**: strengthen `i4GeometryWR21` / `stagesMeetFrontier` to also require that every component of `frontier X` meets `V_s` (requires verifying or enforcing that I1–I3 produce/preserve this property, which is NOT automatic at stage 0 for an arbitrary Morse function `R.function`!).
  - Note also the secondary DESIGN-OPEN point from `SPEC_R2.md` §R2 (`≥ 4` corner crossings of attaching circles in `Fr X ∪ (X ∩ V_s)`): `HandleSiteR2`'s `.mixed s` core has a single flat face (2 corner crossings). If Option 1 is adopted, I4b still must either show every generator in `H_2(X, ∂⁻_n X)` can be homotoped to `≤ 2` corner crossings (or pushed wholly into `Fr X` / single mixed face) or extend `HandleSiteR2`.
