# CHAIN TO `i5GeometryW R` — LEAD-R16-AGY-H1-I5

Target: `Poincare4D.H1.Handle.i5GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 4 (seqProg (stepW i5Allowed))` where `i5Allowed := fun _ p k => p = .interior ∧ k = 2`.
Consumer: `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry` (`H1I2Status.lean`).

## 1. Dependency DAG

```
i5GeometryW R                                                FROZEN TARGET (H1HandleTargetR2)
 └─ i5GeometryW_of_leaves                                    REDUCTION (T2: I5CReduction)
     ├─ FrontierPi1FGLeaf U                     [I5a, M]     -> initial finite loop family for Inv5
     ├─ FiniteFrontierNullHomotopyLeaf R        [I5b-1, S]   -> d = 1, band R m b, null-homotopies
     ├─ TransverseDiskApproximationLeaf U       [I5b-2, XL]  -> pairwise disjoint smooth transverse 2-disks
     ├─ InnermostDiskPeelingLeaf U              [I5b-3, L]   -> innermost sub-disk HandleSiteR2 + collar
     ├─ TransverseOuterSiteLeaf U (or proved)   [I5c-0, S]   -> empty interiorMeet => HandleSiteR2
     ├─ NeatTransversePersistenceLeaf U (or pr) [I5c-1, S]   -> off-support NeatFrontier keeps transversality
     ├─ InteriorTwoHandlePi1Leaf U              [I5c-2, M-L] -> GeneratesPi1Normal across HandleResultR2
     ├─ InteriorTwoHandleInv123Leaf U           [I5d-1, M]   -> Inv1, Inv2, Inv3 across HandleResultR2
     └─ InteriorTwoHandleInv4Leaf U             [I5d-2, M-L] -> Inv4 across HandleResultR2
```

(The two small structural lemmas `TransverseOuterSite` and `NeatTransversePersistence` plus `FiniteFrontierNullHomotopyLeaf` and `FrontierPi1FGLeaf` are candidates for immediate unconditional proof in T3; in `I5CStatements.lean` we freeze the minimal clean leaf interfaces and prove `i5GeometryW_of_leaves` unconditionally from them.)

## 2. Fundamental-Group & Homology Library Audit (Tree & Mathlib)

| Fact Needed | Mathlib | Repository Tree (File & Name) | In `union_r2`? | Notes |
|---|---|---|---|---|
| Finite generation of `π₁` of a compact manifold | **NONE** | `differential-geometry/DifferentialGeometry/Topology/FundamentalGroup/FiniteGeneration/CompactFundamentalGroup.lean`: `GC.Topology.compact_metric_fundamentalGroup_fg`, `GC.Topology.compact_normed_charts_fundamentalGroup_fg` (via `FiniteLocalCover.lean`: `exists_finite_pairwise_simplyConnected_cover`, `CoverConnectors.lean`: `groupFG_of_finite_pairwise_cover`, `FiniteCoverGroups.lean`: `groupFG`) | **NO** (source only) | Also `compact_normed_charts_fundamentalGroup_fg` is boundaryless (`ChartedSpace E X`); `frontier X` has boundary (`ChartedSpace (EuclideanHalfSpace 4)`), requiring `StronglyLocallyContractibleSpace (EuclideanHalfSpace 4)` + componentwise metric proof. |
| Seifert–van Kampen theorem | **NONE** (only categorical `CategoryTheory/Limits/VanKampen.lean`) | `DifferentialGeometry/Topology/VanKampen/Based.lean`: `VanKampen.fundamentalGroup_isPushout`; `AmalgamatedProduct.lean`: `VanKampen.fundamentalGroupEquivAmalgamatedProduct`; `FreeProduct.lean`: `VanKampen.fundamentalGroupEquivFreeProduct`; `SimplyConnectedUnion.lean`: `simplyConnectedSpace_of_open_cover`, `simplyConnectedSpace_iff_fundamentalGroup_subsingleton` | **YES** | Full based pushout in `GrpCat` and `≃*` with `Monoid.PushoutI` are compiled in `union_r2`. |
| Effect of attaching a 2-handle / 2-disk on `π₁` (`π₁(M) ↠ π₁(M ∪_{S¹} D²)` killing `[∂D²]`) | **NONE** | **NONE** directly. Building blocks in `union_r2`: `VanKampen.fundamentalGroup_isPushout`, `VanKampen.fundamentalGroupEquivAmalgamatedProduct`, `FundamentalGroup.HomotopyEquiv.fundamentalGroupMulEquivOfHomotopyEquiv`, `FundamentalGroup.BasepointChange.fundamentalGroupChangeBasepoint`, `FundamentalGroup.Nullhomotopy.fundamentalGroup_map_eq_one_of_nullhomotopic`. | **NO** (must derive) | Standard handle retractions exist in `DifferentialGeometry/Topology/Handle/Retraction.lean` (`union_r2`), and 1-handle non-simple-connectivity in `Handle/SimplyConnected.lean` (not `union_r2`), but no 2-handle `π₁` quotient theorem exists. |
| Effect of removing a 2-handle / attaching 3-disk cocore along `S²` on `π₁` (`π₁(M') ≃ π₁(M' ∪_{S²} D³)`) | **NONE** | **NONE** directly. Building blocks in `union_r2`: `DifferentialGeometry/Topology/FundamentalGroup/Sphere.lean`: `sphereTwoSimplyConnectedSpace`, `simplyConnectedSpace_sphere_of_two_le`; `VanKampen.FreeProduct.fundamentalGroupEquivFreeProduct`; `VanKampen.Based.fundamentalGroup_isPushout`. | **NO** (must derive) | Follows from van Kampen on `U₁ = (M' ∪ D³) \ {0} ≃ M'`, `U₂ = int D³` (contractible), `U₁ ∩ U₂ ≃ S²` (simply connected). |
| Basepoint change & homotopy invariance of `π₁` | `Mathlib/AlgebraicTopology/FundamentalGroupoid/{FundamentalGroup,InducedMaps,SimplyConnected}.lean` | `DifferentialGeometry/Topology/FundamentalGroup/BasepointChange.lean`: `fundamentalGroupChangeBasepoint`, `fundamentalGroupChangeBasepoint_connector`; `HomotopyEquiv.lean`: `fundamentalGroupMulEquivOfHomotopyEquiv` | **YES** | Directly used in `GeneratesPi1Normal` and `retract_core`/`retract_cocore` transport. |
| Relative homology, excision, sphere/contractible homology (for `Inv4`) | `Mathlib/Algebra/Homology/HomologySequence.lean` | `DifferentialGeometry/External/CanonicalTopology/Topology/Homology/`: `Relative.lean` (`integralRelativeHomology`, `integralRelative_exact_*`, `integralRelativeConnectingEquivOfContractible`), `OpenExcision.lean` (`integralRelativeOpenExcisionIso`), `RelativeFunctoriality.lean`, `RelativeHomeomorphism.lean`, `Homotopy.lean`, `SphereHomologyVanishing.lean` (`integralSphereHomology_subsingleton`), `ConnectedZeroHomology.lean` (`integralSingularHomologyZeroMapEquiv`), `RelativeMayerVietoris.lean` | **YES** | Exact sequence of a triple `(X, B, A)` is **NONE** directly packaged; derived from `integralRelativeChains` short exact sequence + `HomologySequence`. |

## 3. Exact Proposed Statements, Target Clauses Fed, and Size Classes

### Shared Definitions (in `I5CStatements.lean`)

1. **`GeneratesPi1Normal`** (feeds `Inv5`):
   ```lean
   def GeneratesPi1Normal {M : Type*} [TopologicalSpace M] {r : ℕ}
       (base : Fin r → M) (loop : ∀ i, Path (base i) (base i)) : Prop :=
     ∀ x : M, Subgroup.normalClosure
       { g : FundamentalGroup M x | ∃ (i : Fin r) (β : Path x (base i)),
         g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦loop i⟧) } = ⊤
   ```
   When `r = 0`, `GeneratesPi1Normal Fin.elim0 Fin.elim0 ↔ ∀ x : M, Subsingleton (FundamentalGroup M x)` (literal `Inv5`).

2. **`circleLoop`** and **`boundaryLoop`** (feeds `HandleSiteR2.attaching` → `GeneratesPi1Normal`):
   The canonical boundary loop `t ↦ (cos(2πt), sin(2πt))` on `sphere (0 : Disk 2) 1`, mapped by `D : Disk 2 → W U` into `frontier X`.

3. **`oppositeSide X mode`**:
   `oppositeSide X .attach := interior X`, `oppositeSide X .subtract := Xᶜ`.

4. **`TransverseInteriorDisk X N B`** (feeds `HandleSiteR2` fields `k = 2`, `placement = .interior`, `core`, `smooth`, `injOn`, `immersion`, `in_stratum`, `attaching`, `transverse`, `face_transverse`, and `O ⊆ B`):
   ```lean
   structure TransverseInteriorDisk (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)) where
     map : Disk 2 → W U
     smooth : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ map
     injOn : InjOn map (closedBall 0 1)
     immersion : ∀ z ∈ closedBall (0 : Disk 2) 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel map z)
     in_band : map '' closedBall 0 1 ⊆ B
     in_interior : map '' closedBall 0 1 ⊆ interiorStratum U
     boundary_frontier : map '' sphere 0 1 ⊆ frontier X
     transverse_level : ∀ z ∈ closedBall (0 : Disk 2) 1, map z ∈ frontier X →
       fderiv ℝ (N.ρ ∘ map) z ≠ 0
     transverse_boundary : ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ map) z z ≠ 0
   ```
   Let `interiorMeet X D := ball (0 : Disk 2) 1 ∩ D.map ⁻¹' frontier X` and
   `interiorMeetComps X D := { C : Set (Disk 2) | ∃ z ∈ interiorMeet X D, C = connectedComponentIn (interiorMeet X D) z }`.

### Leaf Statements

| # | Leaf Name | Exact Proposed Lean Statement | Target Clauses Fed | Size | Risk |
|---|---|---|---|---|---|
| L1 | `FrontierPi1FGLeaf U` | `∀ (X : Set (W U)) (N : NeatFrontier U X), IsCompact (frontier X) → ∃ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)), GeneratesPi1Normal base loop` | `Inv5` (starting finite generating set) | M | Low–Med (provable in T3) |
| L2 | `FiniteFrontierNullHomotopyLeaf R` | `∀ (m h : ℕ) (X : Set (W U)), IsClosed X → X ⊆ {x \| R.inputs.level (m + 1) < R.function x} → ∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)), ∃ b : ℕ, h ≤ b ∧ ∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val), ∀ z, F z ∈ band R m b` | `improvementGeometry`: `d = 1`, `b ≥ h`, `O ⊆ band R m b` | S | Very Low (provable in T3) |
| L3 | `TransverseDiskApproximationLeaf U` | `∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → ∀ (B : Set (W U)), IsOpen B → ∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)), GeneratesPi1Normal base loop → (∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val), ∀ z, F z ∈ B) → ∃ D : Fin r → TransverseInteriorDisk X N B, Pairwise (fun i j => Disjoint (D i).disk (D j).disk) ∧ GeneratesPi1Normal (fun i => (D i).boundaryBase) (fun i => (D i).boundaryLoop)` | `HandleSiteR2.{smooth,injOn,immersion,in_stratum,attaching,transverse}`, `Pairwise Disjoint`, `GeneratesPi1Normal`, `O ⊆ B` | **XL** | **RISKIEST** |
| L4 | `InnermostDiskPeelingLeaf U` | `∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)) (D : TransverseInteriorDisk X N B), (interiorMeetComps X D).Finite ∧ ((interiorMeet X D).Nonempty → ∃ (mode : Mode) (e : Disk 2 → Disk 2) (V : Set (Disk 2)), ContMDiff 𝓘(ℝ, Disk 2) 𝓘(ℝ, Disk 2) ∞ e ∧ InjOn e (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧ e '' closedBall 0 1 ⊆ ball 0 1 ∧ IsOpen V ∧ V ⊆ ball 0 1 ∧ e '' closedBall 0 1 ⊆ V ∧ e '' sphere 0 1 ⊆ interiorMeet X D ∧ D.map '' (e '' ball 0 1) ⊆ coreSide X mode ∧ (∀ z ∈ sphere 0 1, Transverse mode (N.ρ ∘ D.map ∘ e) z) ∧ D.map '' (V \ e '' closedBall 0 1) ⊆ oppositeSide X mode)` | `HandleSiteR2.{k,placement,core,smooth,injOn,immersion,in_stratum,attaching,side,transverse,face_transverse}`, `iterProg` step count `L`, clean deletion of interior circles | **L** | **HIGH** |
| L5 | `InteriorTwoHandlePi1Leaf U` | `∀ (mode : Mode) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → ∀ (S : Fin 1 → HandleSiteR2 X N mode), (S 0).placement = .interior → (S 0).k = 2 → ∀ (O : Set (W U)), IsOpen O → (S 0).disk ⊆ O → ∀ (Res : HandleResultR2 X N mode S O), (∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)), (∀ i t, (loop i t).val ∉ closure O) → GeneratesPi1Normal base loop → GeneratesPi1Normal (liftUntouchedBase base) (liftUntouchedLoop loop)) ∧ (∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)), (∀ i t, (loop i t).val ∉ closure O) → GeneratesPi1Normal (Fin.cons (siteBoundaryBase (S 0)) base) (Fin.cons (siteBoundaryLoop (S 0)) loop) → GeneratesPi1Normal (liftUntouchedBase base) (liftUntouchedLoop loop))` | `Inv5` induction (preserved by innermost moves, generator dropped by outermost move) | M–L | Medium |
| L6 | `InteriorTwoHandleInv123Leaf U` | `∀ (mode : Mode) (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 3 n X → ∀ (S : Fin 1 → HandleSiteR2 X N mode), (S 0).placement = .interior → (S 0).k = 2 → ∀ (O : Set (W U)), IsOpen O → IsCompact (closure O) → (S 0).disk ⊆ O → ∀ (Res : HandleResultR2 X N mode S O), InvUpTo 3 n Res.tail` | `InvUpTo 5` clauses `Inv1`, `Inv2`, `Inv3` | M | Low–Med |
| L7 | `InteriorTwoHandleInv4Leaf U` | `∀ (mode : Mode) (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → Inv4 n X → ∀ (S : Fin 1 → HandleSiteR2 X N mode), (S 0).placement = .interior → (S 0).k = 2 → ∀ (O : Set (W U)), IsOpen O → (S 0).disk ⊆ O → ∀ (Res : HandleResultR2 X N mode S O), Inv4 n Res.tail` | `InvUpTo 5` clause `Inv4` | M–L | Medium |

### Directly Proved Reduction & Structural Lemmas (No Extra Leaves Needed)

1. **`neat_fderiv_pos_mul`** (`I5CNeatTransverse.lean`, S): Two `NeatFrontier`s whose closed sets agree on an open neighborhood of `w ∈ frontier X` have `mfderiv` proportional by a strictly positive scalar at `w` — so `TransverseInteriorDisk` survives every handle move whose support closure misses the remaining intersection points, for **arbitrary** `Res.neat`.
2. **`outerSite_of_empty_interiorMeet`** (`I5COuterSite.lean`, S): When `interiorMeet X D = ∅`, `D` itself directly builds a `HandleSiteR2 X N mode` with `k = 2`, `placement = .interior` (choosing `mode = .attach` if `D.map 0 ∉ X`, `.subtract` if `D.map 0 ∈ interior X`, and deducing `Transverse mode` from `transverse_boundary` + connectedness of `ball 0 1` and `sphere 0 1`).
3. **`i5GeometryW_of_leaves`** (`I5CReduction.lean`, M): Combines L1–L7 via well-founded/explicit-`ℕ` induction on `(r, ∑ i, ncard (interiorMeetComps X (D i)))` inside `iterProg (stepW i5Allowed)` with `d = 1` and deterministic step count `L = ∑ i, (ncard (interiorMeetComps X (D i)) + 1)`.
   - Notice: because `L = ∑ (c_i + 1)` is computed purely from the initial transverse disk family `D` BEFORE step 1, and each step strictly decrements `∑ (c_i + 1)` by **at least 1** (in fact by **exactly 1** if `e '' sphere 0 1` is a single component, or we pad any extra step with the empty batch `j = 0, O = ∅` using `iterProg_mono`!), the fixed-`L` quantifier of `seqProg (stepW i5Allowed)` is satisfied **exactly**!
   - **PAD TRICK (`iterProg_stepW_mono`)**: If `iterProg (stepW i5Allowed) L B X N (fun Y _ => Q Y)` holds, then for any `L' ≥ L`, `iterProg (stepW i5Allowed) L' B X N (fun Y _ => Q Y)` holds by prepending/appending empty batches `j = 0, O = ∅` (where `Res.outside : Res.tail \ ∅ = X \ ∅` gives `Res.tail = X`!). So even if an innermost move removes `≥ 1` components at once (dropping the sum by `≥ 1`), `iterProg` up to the upfront bound `L₀ = ∑ (c_i + 1)` works cleanly!
