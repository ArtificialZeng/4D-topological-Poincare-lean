# HANDOFF — LEAD-R17-H1-I4R24

- **Overall Status**: **REDUCED** (I4 open leaves under R24: **1**; `2 → 1`). Frozen `I4C.i4GeometryWR22 R` is NOT closed unconditionally.
- **T1 Independent Attack (`TRUTH.md`)**: Completed with compiled evidence on all three R24 statements (`I4Stage1ConnectedR24` **PROVED**; `I4Stage2ConnectedR24` **SURVIVES**; `I4Stage2ConnectedHalfPrepLeaf` **SURVIVES WITH COMPILED STRUCTURAL OBSTRUCTION** near the top of `band R m b₂`).
- **T2 & T3 Gate Roots**: Both built cleanly on arbitrary `R : OriginalRealization U` with zero extra hypotheses.
- **T4 + Rule 3.5 Repair**: Built an obstruction-free fixed-band Step-1 leaf (`I4U.I4Stage2ConnectedHalfPrepLeafR2`), re-proved the assembly to **EXACT frozen** `I4T.I4Stage2ConnectedR24 R` and `I4C.i4GeometryWR22 R`, and reduced the entire Step-1 geometric leaf down to ONE minimal 4-manifold smooth-arc leaf (`I4U.I4HomotopicHalfArcLeaf R`).
- **Scope Hygiene**: `source/` contains **13** modules (`3241` lines total), ALL ≤ 298 lines, ALL matching latest exit-0 receipts in `build/` with verified SHA-256 match. A constant-level Lean environment audit (`dev/probe/AuditConstants.lean`, output kept at `dev/probe/runs/060-AuditConstants/log.txt`, exit 0) walked all **141** constants across all 13 modules (including `_private.*`) and confirmed **0 violations**: zero names ending in or containing `_unsafe_rec`, zero `isUnsafe`, zero `partial`/`non-safe` definitions, zero `opaque`/`axiom` declarations, zero `implemented_by` attributes, and every constant depends strictly on `[propext, Classical.choice, Quot.sound]`. Exact gate-root types and all 22 headline theorems were re-verified in `dev/probe/AuditI4U.lean` (`dev/probe/runs/061-AuditI4U/log.txt`, exit 0).

---

## 1. Gate Roots & Module / Receipt Inventory

### Gate Roots (exact required names & types, arbitrary `R : OriginalRealization U`)
1. **T2 Gate Root (`PROVED`, unconditional)**:
   - `Poincare4D.H1.Handle.I4U.i4Stage1ConnectedR24_holds (R : OriginalRealization U) : I4T.I4Stage1ConnectedR24 R`
   - Module: `source/I4UStage1R24.lean` | Receipt: `build/I4UStage1R24-001.json` (exit 0)
   - Axioms: `[propext, Classical.choice, Quot.sound]`
   - Non-vacuity: **PROVED** — `I4U.stage1ConnectedR24_removes_arch_on_archTail` (non-arch-free polynomial `archTail n Φ`) and `I4U.exists_anchored_r24_stage1_discharged` (ambient homotopy 4-sphere producer).
2. **T3 Gate Root (`REDUCED` to 1 frozen R24 leaf)**:
   - `Poincare4D.H1.Handle.I4U.i4GeometryWR22_of_half_prep_leaf (R : OriginalRealization U) : I4T.I4Stage2ConnectedHalfPrepLeaf R → I4C.i4GeometryWR22 R`
   - Module: `source/I4UStage1R24.lean` | Receipt: `build/I4UStage1R24-001.json` (exit 0)
   - Axioms: `[propext, Classical.choice, Quot.sound]`
   - Remaining hypothesis: `I4T.I4Stage2ConnectedHalfPrepLeaf R` (1 open leaf under frozen R24; see Section 4 for compiled structural obstruction).
   - Non-vacuity: **PROVED** for ambient input (`I4U.exists_anchored_r24_stage1_discharged`); the remaining hypothesis `I4T.I4Stage2ConnectedHalfPrepLeaf R` is **OPEN** (and structurally obstructed near the top of `band R m b₂`).

### Complete `source/` Inventory (`Poincare4D.H1.Handle.I4U`, 13 modules, all exit 0)

| Module | Lines | Official Receipt | Exit | SHA-256 (12) | Role |
|---|---:|---|---:|---|---|
| `I4UStage1R24` | 128 | `build/I4UStage1R24-001.json` | 0 | `454bdbcd6a3c` | T2 gate root `i4Stage1ConnectedR24_holds`, T3 gate root `i4GeometryWR22_of_half_prep_leaf`, non-vacuity |
| `I4UHalfCorePreserve` | 185 | `build/I4UHalfCorePreserve-001.json` | 0 | `3a14a7b99944` | Single `.half` 1-handle preserves `ConnectedStage2Core` + `I4ArchFree` (`∀ Res`); `g = 0` check; `b₁ = b₂` forcing |
| `I4UBandReflect` | 283 | `build/I4UBandReflect-001.json` | 0 | `cf71e839de1a` | `bandRelPi1From_self_of_single_half_one` (compiled top-of-band obstruction on `I4Stage2ConnectedHalfPrepLeaf`) |
| `I4UPairedSquareClass` | 288 | `build/I4UPairedSquareClass-001.json` | 0 | `de891caaa676` | Connected-frontier single frontier loop & band-confined paired square + relative 2-disk for ANY `g` |
| `I4UInteriorDiskPush` | 296 | `build/I4UInteriorDiskPush-001.json` | 0 | `6601ae7c7e0d` | `frontier_disk_push_into_interiorStratum`: pushes any frontier-only disk in `B` into `B ∩ interiorStratum U` |
| `I4UHalfPrepRetract` | 273 | `build/I4UHalfPrepRetract-001.json` | 0 | `1ae0495429b4` | `traceMinus_connecting_injective`, `half_retract_disk_to_interior_frontier` (soup-can retract + interior push) |
| `I4UPathSubdiv` | 246 | `build/I4UPathSubdiv-001.json` | 0 | `1f815a8e83d2` | Lebesgue path subdivision, square edge homotopy, radial strong deformation retract of `(F ∪ D) \ {f 0}` |
| `I4UDisk2Lift` | 220 | `build/I4UDisk2Lift-001.json` | 0 | `aa0c50f8cfc6` | `disk2_attachment_lifts_paths` (unconditional 2-disk path lifting, zero Van Kampen / WF recursion) |
| `I4UDisk1Straighten` | 289 | `build/I4UDisk1Straighten-002.json` | 0 | `ac013c65c17a` | `disk1_attachment_straightens_paths` (unconditional 1-disk path straightening via `Nat.rec`, zero `_unsafe_rec`) |
| `I4UFrontierRelPi1` | 276 | `build/I4UFrontierRelPi1-001.json` | 0 | `0314ac5ba4da` | `FrontierRelPi1InBand` definition, paired-square supplier, Step-2 preservation (`frontierRelPi1InBand_of_single_interior_two`) |
| `I4UFrontierRelPi1Half` | 291 | `build/I4UFrontierRelPi1Half-002.json` | 0 | `eb52e2a700a1` | Step-1 preservation (`frontierRelPi1InBand_of_single_half_one`) for single `.half s` `k = 1` handles |
| `I4UHalfPrepR2` | 168 | `build/I4UHalfPrepR2-002.json` | 0 | `a46b54449cf2` | Rule 3.5 repaired leaf `I4Stage2ConnectedHalfPrepLeafR2`, Step-2 compilation to frozen `I4Stage2ConnectedR24` & `i4GeometryWR22`, non-vacuity |
| `I4UHomotopicHalfArc` | 298 | `build/I4UHomotopicHalfArc-002.json` | 0 | `176d4bc64663` | T4 full assembly: reduces `I4Stage2ConnectedHalfPrepLeafR2` & frozen `i4GeometryWR22` to `I4HomotopicHalfArcLeaf` |

---

## 2. Non-Vacuity & Producer Table (Rules 3.1 & 3.5)

| Statement / Input | Label | Producer / Witness |
|---|---|---|
| `I4T.I4Stage1ConnectedR24 R` | **PROVED** (unconditional) | `I4U.i4Stage1ConnectedR24_holds` (`I4UStage1R24`); inhabited on actual `archTail n Φ` by `I4U.stage1ConnectedR24_removes_arch_on_archTail` and anchored homotopy 4-spheres by `I4U.exists_anchored_r24_stage1_discharged` |
| `I4C.i4GeometryWR22 R` (from frozen R24) | **REDUCED** | `I4U.i4GeometryWR22_of_half_prep_leaf` — remaining leaf: `I4T.I4Stage2ConnectedHalfPrepLeaf R` (OPEN, obstructed near top of band) |
| `I4T.I4Stage2ConnectedR24 R` (from Rule 3.5 repair) | **REDUCED** | `I4U.i4Stage2ConnectedR24_of_half_prep_leaf_R2` — remaining leaf: `I4U.I4Stage2ConnectedHalfPrepLeafR2 R` (OPEN); ambient non-vacuity: `I4U.exists_anchored_r24_half_prep_R2` |
| `I4U.I4Stage2ConnectedHalfPrepLeafR2 R` | **REDUCED** | `I4U.i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc` — remaining leaf: `I4U.I4HomotopicHalfArcLeaf R` (OPEN); ambient non-vacuity: `I4U.exists_anchored_r24_homotopic_half_arc` |
| `I4C.i4GeometryWR22 R` (from T4 minimal leaf) | **REDUCED** | `I4U.i4GeometryWR22_of_homotopic_half_arc` — remaining leaf: `I4U.I4HomotopicHalfArcLeaf R` (OPEN) |

---

## 3. Classification of Results (Rule 3.6)

### PROVED (unconditional theorems, standard axioms only)
1. **Stage 1 on R24 closed**: `I4U.subsingleton_connectedComponents_frontier_of_frontierSide`, `I4U.i4Stage1ConnectedR24_holds`, `I4U.stage1ConnectedR24_removes_arch_on_archTail`, `I4U.exists_anchored_r24_stage1_discharged` (`I4UStage1R24`).
2. **T1 verdicts & compiled structural evidence**:
   - `I4U.connectedStage2Core_and_archFree_of_single_half_one`, `I4U.half_prep_holds_at_zero_of_interior_frontier`, `I4U.b1_eq_b2_of_core_above_prev`, `I4U.b1_eq_b2_of_disk_above_prev` (`I4UHalfCorePreserve`).
   - `I4U.bandRelPi1From_self_of_single_half_one` (`I4UBandReflect`).
   - `I4U.connected_frontier_class_has_frontier_loop`, `I4U.band_disk_of_paired_square`, `I4U.connected_frontier_class_has_band_paired_square_and_disk` (`I4UPairedSquareClass`) — proves connected frontier removes `I4T.exists_coprime_cyclic_rank_one`.
3. **T4 topological/homological engines (all unconditional)**:
   - `I4U.frontier_disk_push_into_interiorStratum` (`I4UInteriorDiskPush`).
   - `I4U.traceMinus_connecting_injective`, `I4U.half_retract_disk_to_interior_frontier` (`I4UHalfPrepRetract`).
   - `I4U.disk2_attachment_lifts_paths` (`I4UDisk2Lift`) & `I4U.disk1_attachment_straightens_paths` (`I4UDisk1Straighten`).
   - `I4U.frontierRelPi1InBand_of_bandRelPi1From`, `I4U.frontierRelPi1InBand_of_single_interior_two` (`I4UFrontierRelPi1`), and `I4U.frontierRelPi1InBand_of_single_half_one` (`I4UFrontierRelPi1Half`).
   - `I4U.nonempty_frontierSide_of_ne_zero`, `I4U.band_disk_in_core_of_paired_square` (`I4UHomotopicHalfArc`).

### REDUCED (exact remaining hypotheses)
1. **Frozen R24 gate root**: `I4U.i4GeometryWR22_of_half_prep_leaf` — reduces `I4C.i4GeometryWR22 R` to 1 frozen leaf: `I4T.I4Stage2ConnectedHalfPrepLeaf R`.
2. **Rule 3.5 fixed-band repair**: `I4U.i4Stage2ConnectedR24_of_half_prep_leaf_R2` & `I4U.i4GeometryWR22_of_half_prep_leaf_R2` (`I4UHalfPrepR2`) — bypass the `b₁ = b₂` obstruction while recovering **exact frozen** `I4T.I4Stage2ConnectedR24 R` and `I4C.i4GeometryWR22 R` from `I4U.I4Stage2ConnectedHalfPrepLeafR2 R`.
3. **T4 minimal 4-manifold leaf reduction**: `I4U.i4Stage2ConnectedHalfPrepLeafR2_of_homotopic_half_arc` & `I4U.i4GeometryWR22_of_homotopic_half_arc` (`I4UHomotopicHalfArc`) — reduce BOTH `I4Stage2ConnectedHalfPrepLeafR2 R` and frozen `I4C.i4GeometryWR22 R` to the single 4-manifold smooth-arc leaf `I4U.I4HomotopicHalfArcLeaf R`.

### REFUTED
- **None literally refuted** (no `¬ P R` compiled on an actual `OriginalRealization U`).
- **Compiled structural obstruction on `I4T.I4Stage2ConnectedHalfPrepLeaf`**: `I4U.b1_eq_b2_of_core_above_prev`, `I4U.b1_eq_b2_of_disk_above_prev` (`I4UHalfCorePreserve`), and `I4U.bandRelPi1From_self_of_single_half_one` (`I4UBandReflect`) prove that whenever `b₂ = b₁₀ + 1` and either the subtracted core or the prepared disk `f` reaches `originalTail R b₁₀`, `I4Stage2ConnectedHalfPrepLeaf` forces `b₁ = b₂` and hence forces `BandRelPi1From (band R m b₂) (band R m b₂) X` (for any `j ≤ 1` move with `closure O ⊆ band R m b₂`), which is NOT supplied by `Stage2BandState` when `b₁₀ < b₂`.

### NOT BUILT
- Unconditional proof of `I4T.I4Stage2ConnectedHalfPrepLeaf R` (obstructed near top of `band R m b₂`).
- Unconditional proof of `I4U.I4Stage2ConnectedHalfPrepLeafR2 R` or `I4U.I4HomotopicHalfArcLeaf R` (requires homotopy-preserving smooth 1-handle arc approximation in the 4-manifold `X ∩ band R m b₂ ∩ sideSet U (minusSide n)`; note that existing `H1I2.arcSiteLeaf_holds` forgets the homotopy class of `A.path`).
- Unconditional proof of `I4C.i4GeometryWR22 R`.

---

## 4. Next Steps & Lead Decisions Needed

1. **Adopt the Rule 3.5 fixed-band repair (`I4U.I4Stage2ConnectedHalfPrepLeafR2` → `I4U.I4HomotopicHalfArcLeaf`) for the next Stage-2 dispatch?**
   - **Recommended: YES.** It preserves **EXACT frozen** `I4T.I4Stage2ConnectedR24 R` and `I4C.i4GeometryWR22 R` (already re-proved with non-vacuity in `I4UHalfPrepR2` and `I4UHomotopicHalfArc`), eliminates the compiled `b₁ = b₂` forcing trap in `I4T.I4Stage2ConnectedHalfPrepLeaf`, and discharges all homology, soup-can retraction, interior-stratum disk push, core/arch-free preservation, and fixed-band `FrontierRelPi1InBand` persistence unconditionally.
2. **Exact remaining task to close `I4C.i4GeometryWR22 R` completely**:
   - Prove `I4U.I4HomotopicHalfArcLeaf R`: given a closed neat tail `X` with `ConnectedStage2Core R m n X`, `Stage2FixedBandState R m n b₂ X`, `x₀ ∈ frontierSide (minusSide n) X`, and a continuous loop `δ : Path xS xS` inside the 4-manifold-with-boundary `M₄ := X ∩ band R m b₂ ∩ sideSet U (minusSide n)` (whose boundary `∂M₄ = frontierSide (minusSide n) X` is a closed connected 3-manifold), construct ONE smooth embedded transverse `.half (minusSide n)` 1-handle core `(S 0).core : D¹ → M₄` (with open `O`, `(S 0).disk ⊆ O`, `closure O ⊆ band R m b₂`) and a loop `δ'` in `frontier X ∪ (S 0).disk` homotopic to `δ` in `M₄`.
   - **Concrete geometric recipe in `M₄` (dim 4, `∂M₄` dim 3)**:
     1. Perturb the basepoint `x₀` along a short collar arc in `∂M₄` to two distinct boundary points `p ≠ q ∈ ∂M₄`, and push the interior of `δ` slightly into `int(M₄)` via the `N.ρ` collar flow (`hcCompactLevelCollarsTarget_holds`), keeping `δ` inside `band R m b₂` and preserving its homotopy class rel `∂M₄` (note `∂M₄` is connected!).
     2. Approximate the interior path by a smooth path in `int(M₄)` within a tiny geodesic/chart tube (preserving homotopy class by linear interpolation in charts!).
     3. By general position in dimension `4 > 2·1 = 2` (Whitney embedding for 1-manifolds in 4-manifolds; `DGP` / smooth chart perturbation), perturb the smooth immersion to a smooth embedding `c : [-1, 1] ↪ M₄` transverse to `∂M₄` at `±1` with `c((-1, 1)) ⊆ int(M₄)` and `c([-1, 1]) ⊆ band R m b₂` (still homotopic to the shifted `δ` in `M₄`!).
     4. Package `c` as a `.half (minusSide n)` `k = 1` `HandleSiteR2`, choose an open neighborhood `O` of `c([-1, 1])` with `closure O ⊆ band R m b₂` (compactness of `c([-1, 1])` + normality/regularity of `W U`), and close `δ'` by concatenating the collar arc from `x₀` to `p` in `frontierSide`, `c` along `(S 0).disk`, and a frontierSide path from `q` back to `x₀` — wait: check the homology/homotopy class of the closing arc in `∂M₄`! To guarantee `δ' ≃ δ` rel `x₀` (not just up to a `π₁(∂M₄)` loop!), simply choose `p, q` inside a contractible 3-ball chart `B³ ⊂ ∂M₄` around `x₀` so the short boundary arcs `x₀ → p` and `q → x₀` stay in `B³` and contract directly back to `x₀`!
