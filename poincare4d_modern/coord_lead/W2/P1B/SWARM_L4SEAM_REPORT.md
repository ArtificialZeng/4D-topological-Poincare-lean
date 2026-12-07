# Frontier #5 (`SwarmL4CoreSurgerySeam` Items 2 & 3) — AGY #15 Handoff Report (`OAI_SwarmL4Seam_*`)

## 1. Executive Summary

Both `OAI_SwarmL4Seam_*` modules have been implemented, built cleanly into the hot `.direct/` overlay via `zsh coord_lead/W2/P1B/build-direct.sh`, verified for **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 anonymous `instance`, 0 legacy `OAI_SwarmTower_BodyStages4D` imports**, and passed **8/8 rooted `coord_lead/tools/gate_file.sh` kernel closure walks** with axioms strictly `[propext, Quot.sound, Classical.choice]`.

| Artifact | Lines | Size | SHA-256 |
| --- | ---: | ---: | --- |
| `Poincare4DModern/Core/OAI_SwarmL4Seam_BalancedDual4D.lean` | 2,851 | 180,250 B | `8cce001482f44224b03ee6f1bb9c1c425863011dfef4108f106465aba04acc3c` |
| `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmL4Seam_BalancedDual4D.olean` | — | 8,929,024 B (8.5M) | `261c04a325610ba12320a0aef51c27e30c5c5ecc905c6ad09ad8290f56def34c` |
| `Poincare4DModern/Core/OAI_SwarmL4Seam_CrossIndexSep4D.lean` | 1,671 | 106,598 B | `c7fbb175ec9b6608c4b8cff1513e1ce71ec07a88a14b91b0ad17c3d279b6c67b` |
| `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmL4Seam_CrossIndexSep4D.olean` | — | 5,307,776 B (5.1M) | `1dcfd8c440df56395666ff937393ca4e98f579897c9a873d5914842c78bb43a5` |
| **Total** | **4,522** | **14.2 MB `.olean`** | **28 exported theorems, 8/8 rooted gates PASS** |

---

## 2. Exported Theorem Inventory & `#print axioms`

All 28 exported theorems across both modules were checked with `#print axioms` during compilation and depend **strictly** on `[propext, Classical.choice, Quot.sound]`.

### 2.1 `Poincare4DModern/Core/OAI_SwarmL4Seam_BalancedDual4D.lean` (13 theorems — Item 2A)

| Line | Theorem | Role |
| ---: | --- | --- |
| 84 | `l4Seam_spherePatch_compl_nonempty` | Nonemptiness of the complement of the frozen product patch `Q.patch k` on `S²`. |
| 170 | `l4Seam_balanced_dualLatitude_cap` | Upgrades `l4Disk_dualLatitude_genericCap_in_surgeryRoom` into a kink-balanced punctured latitude cap (`discSelfInterSignSum = 0`) using `l4Disk_balance_selfInter_by_kinks` inside a double-point-free interior ball avoiding `Q.patch k`, all bodies, caps, and outer collars. |
| 378 | `l4Seam_balanced_closedDual_sphere` | Glues the kink-balanced latitude cap with the frozen hemisphere `Q.patch k` into a balanced closed immersed dual sphere `S_bal : S² → M` (`e = 0`, single transverse intersection with `Q.patch k`, disjoint from all foreign bodies/caps/collars). |
| 633 | `l4Seam_dualParallelSlice` | Produces arbitrarily many disjoint parallel pushoff slices `S_bal^(m)` off `S_bal` inside the tubular normal neighborhood `W_dual` while staying inside the surgery room and away from obstacles. |
| 916 | `l4Seam_radialCollarPushDiffeo` | Explicit `C^∞` ambient diffeomorphism (`SmoothDiffeo4D M`) supported inside the re-rooted Stage-1 collar annulus pushing any compact cap set `K_cap` (disjoint from `range (OG.b_W k).map`) completely off the outer collar half `{1/2 - δ ≤ ‖(Q.diskReparam k).symm p.1‖ ≤ 1, ‖p.2‖ ≤ 1}` while fixing the complement pointwise. |
| 1710 | `l4Seam_tube_cap_into_balancedDual` | Body-clear ambient dual tubing (`SmoothCap4D`) pushing a cap's interior transverse intersection off the 3-level body/collar via a parallel pushoff slice of the balanced dual sphere `S_bal`, preserving boundary pointwise, double-point openness, transversality, and triple-point-freeness. |
| 1820 | `l4Seam_annulus_angleLift_with_winding` | Extracts the exact integer winding number `w : ℤ`, shrunken annulus `{d' < ‖u‖ < R'}`, and `C^∞` real angle lift `θ₀` for any nowhere-vanishing smooth `F : Euc2 → Euc2` on `{d < ‖u‖ < R}`. |
| 2075 | `l4Seam_flipV_positive_det` | Automatically orients any `SmoothCap4D` with invertible normal block on `{d < ‖u‖ < R}` to have `0 < det A` everywhere (via identity or `D.flipV`), preserving `discCoreMap4D`, `range core`, and `range framing`. |
| 2320 | `l4Seam_normalRotation_even_nullhomotopic` | Explicit unit-quaternion (`S³ → SO(4)`) nullhomotopy showing `u ↦ normalRotation (u^(2q))` is nullhomotopic in `SO(4)` for every `q : ℤ` (`π₁(SO(4)) ≅ ℤ/2`). |
| 2518 | `l4Seam_evenTwist_preserves_hasNullFrameLoop` | Any even-degree normal twist `2q` preserves `hasNullFrameLoop` (`π₁(SO(4))` framing class). |
| 2545 | `l4Seam_evenTwist_smooth_SO4_isotopy` | Upgrades the quaternion nullhomotopy via a smooth cutoff to an explicit `C^∞` isotopy `H : ℝ × (ℂ \ {0}) → GL(4, ℝ)` with `H(t, u) = normalRotation (u^(2q))` for `t ≤ 0` and `H(t, z) = 1` for `t ≥ 1`. |
| 2729 | `l4Seam_normalBlock_comp_rotateNormal` | Exact normal-block composition law under child-domain normal rotation `rotateNormal`. |
| 2814 | `l4Seam_stage3_parentGauge_oddTwist` | Wraps `l4Disk_parentGauge_twist_stage3_chart` (`swarmNormalGauge`) to flip the parity (`mod 2`) of the relative normal Euler obstruction on a single Stage-3 terminal outlet while fixing the sphere patch and all other generating circles pointwise. |

### 2.2 `Poincare4DModern/Core/OAI_SwarmL4Seam_CrossIndexSep4D.lean` (15 theorems + 5 defs/structures — Items 2B & 3)

| Line | Declaration | Role |
| ---: | --- | --- |
| 91 | `l4Seam_openRoom_threeLevelBase_impossible` | **Formal diagnosis of the `openA` seam-room obstruction**: proves that `SwarmL4ThreeLevelBase` (and hence `SwarmL4CoreSurgerySeam` in frozen `OAI_SwarmL4Disk_Assemble4D`) is uninhabitable whenever `Nonempty OG.κ`, because `(OG.b_W k).map p ∈ closure ((OG.outerCollar k).collarMap '' outerCollarOuterHalf)` cannot lie in any ambient-open `A₀ ⊆ N₀ k ∪ OG.obstacleWExtᶜ`. |
| 113 | `SwarmL4ActualPreOutletCap` (`structure`) | Repaired seam-relative Level-4 pre-outlet cap defined directly atop Codex #3's compiled Item 1 (`T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`) and an open chart/core room `A_int` (no `openA` containing the outer seam, no `balanced = 0`, no collar-germ matching required). |
| 177 | `SwarmL4ActualPreOutletCap.restrictRoom` (`def`) | Monotone restriction of a pre-outlet cap to any smaller open room `A'`. |
| 218 | `swarmL4ActualBaseCarrier` (`def`) | Re-rooted 3-level base carrier `T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap`. |
| 235 | `swarmL4ActualPreCarrier` (`def`) | Compact Level-4 pre-carrier `swarmL4ActualBaseCarrier T ∪ ⋃ t, range (P_cap t).D.disc.core`. |
| 265 | `l4Seam_build_level4Only_of_preCaps` | Automatic per-index Level-4 upgrade (`SwarmL4ActualPreOutletCap` → Codex #3's `SwarmRouteBLevel4Only_ST`), performing kink balancing (`l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift`), Gram–Schmidt/Cramer collar-germ isotopy, `U_mod`/`V_t` thinning, and preserving the exact pre-carrier bound. |
| 448 | `l4Seam_splitAssembly_of_preCarriers` | Assembles pairwise disjoint seam-relative pre-carriers (`HasControlDiameter r ε_T`) into the literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` conclusion via Codex #3's `swarm_level4_only_assembly`. |
| 528 | `SwarmL4SplitCoreSurgerySeam` (`def`) | Repaired non-vacuous seam-relative replacement for `SwarmL4CoreSurgerySeam`, directly atop `SwarmActualRerootedThreeLevel_ST`. |
| 647 | `l4Seam_P1B_assembly_of_splitCoreSeam` | `SwarmL4SplitCoreSurgerySeam → P1BSeparatedGeometricTowerAssemblyV3_v2` (literal frozen target!). |
| 666 | `l4Seam_hP1B_v3_of_splitCoreSeam` | `P1BHeight2CoreCapSeparationV3_v2 → SwarmL4SplitCoreSurgerySeam → hP1B_v3` (literal frozen target!). |
| 712 | `l4Seam_level4_controlRadius_shell_bounds` | Quantitative control-radius inequality chain showing `ε_T` satisfies `≤ η_fill` and `ε_T ≤ (1/20) * sepShellWidth` across adaptive `r`-shells. |
| 753 | `l4Seam_small_set_subset_sepShellBand_of_le_div20` | Containment of any `ε_T`-controlled set anchored in shell `m` inside the open 3-shell band `sepShellBand r m`. |
| 803 | `l4Seam_level4_shell_fiber_finite` | Properness of `r` + `LocallyFinite` ⇒ every adaptive `r`-shell fiber `{k : OG.κ | shellOf k = m}` is `Set.Finite`. |
| 847 | `l4Seam_preCarrier_pairwise_of_shell_neighbors` | Shell-band distance separation: `|shell k - shell l| ≥ 2` ⇒ pre-carriers are automatically disjoint; only same-shell and adjacent-shell (`|m₁ - m₂| ≤ 1`) pairs can interact. |
| 881 | `l4Seam_evenOdd_crossIndex_assembly` | 2-round even/odd adaptive `r`-shell assembly reducing global `Pairwise Disjoint` pre-carriers over an arbitrary (possibly infinite) index type `OG.κ` strictly to even-shell internal disjointness, odd-shell internal disjointness, and even-vs-odd adjacent-shell disjointness (`|2q₁ - (2q₂+1)| ≤ 1`). |
| 980 | `l4Seam_finiteBatch_separate` | Wraps `l4Disk_pushDown_separate_within_tower` on any finite batch `J` inside an open working room `N_win`, producing pairwise core-disjoint caps with `dp_open` (`‖u‖ < 1 ∧ ‖v‖ < 1`) and pointwise-fixed boundaries. |
| 1039 | `l4Seam_finiteBatch_properThin` | Wraps `l4Disk_properThin_level4_cap` over any index family `J`, thinning open-base framings into assigned open rooms `V j` while preserving `discCoreMap4D`, `discSelfInterSignSum`, and outer collar framings. |
| 1182 | `l4Seam_orient_and_extract_winding` | Combines `l4Seam_flipV_positive_det` + `l4Seam_annulus_angleLift_with_winding` to orient any regular Level-4 cap to `0 < det A` and extract its exact kink-adjusted integer winding `w` and `C^∞` angle lift `θ₀`. |
| 1265 | `l4Seam_actualPreOutletCap_of_zeroWinding` | Packages any body/collar-clear, regular, self-transverse, triple-free Level-4 cap with `0 < det A` and vanishing kink-adjusted winding (`w = 0`, proved via `Complex.exp_eq_one_iff` + IVT) directly into a `SwarmL4ActualPreOutletCap` with zero manual `θ₀` construction. |
| 1566 | `l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches` | **Master flagship reduction**: invokes Codex #3's already-proved Item 1 (`swarm_exists_actual_rerooted_threeLevel`) directly and reduces literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` (and hence `hP1B_v3`) strictly to finite-shell even/odd body-clear Level-4 pre-cap batches. |

---

## 3. Rooted Kernel Gate (`coord_lead/tools/gate_file.sh`) Results

All 8 rooted kernel closure walks against `Poincare4DModern/Accept/.direct` exited `0` with `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, and axioms strictly `[propext, Quot.sound, Classical.choice]`:

| # | File | Root Theorem | Visited | Axioms | Gate |
| ---: | --- | --- | ---: | --- | --- |
| 1 | `OAI_SwarmL4Seam_BalancedDual4D.lean` | `Poincare4DModern.Core.l4Seam_balanced_closedDual_sphere` | 61,166 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |
| 2 | `OAI_SwarmL4Seam_BalancedDual4D.lean` | `Poincare4DModern.Core.l4Seam_radialCollarPushDiffeo` | 47,343 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |
| 3 | `OAI_SwarmL4Seam_BalancedDual4D.lean` | `Poincare4DModern.Core.l4Seam_evenTwist_smooth_SO4_isotopy` | 34,733 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |
| 4 | `OAI_SwarmL4Seam_BalancedDual4D.lean` | `Poincare4DModern.Core.l4Seam_stage3_parentGauge_oddTwist` | 49,960 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |
| 5 | `OAI_SwarmL4Seam_CrossIndexSep4D.lean` | `Poincare4DModern.Core.l4Seam_openRoom_threeLevelBase_impossible` | 51,689 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |
| 6 | `OAI_SwarmL4Seam_CrossIndexSep4D.lean` | `Poincare4DModern.Core.l4Seam_P1B_assembly_of_splitCoreSeam` | 58,343 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |
| 7 | `OAI_SwarmL4Seam_CrossIndexSep4D.lean` | `Poincare4DModern.Core.l4Seam_hP1B_v3_of_splitCoreSeam` | 82,291 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |
| 8 | `OAI_SwarmL4Seam_CrossIndexSep4D.lean` | `Poincare4DModern.Core.l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches` | 70,245 | `[propext, Quot.sound, Classical.choice]` | **PASS (`exit=0`)** |

Forbidden-token scan on stripped source code (excluding comments):
- `sorry`: **0** / **0**
- `admit`: **0** / **0**
- `axiom` declarations: **0** / **0**
- `instance` declarations: **0** / **0**
- legacy `OAI_SwarmTower_BodyStages4D`: **0** / **0**

---

## 4. Key Obstructions Diagnosed, Resolved, & Honest Remaining Boundary

### 4.1 Resolved: The `openA` Seam-Room Obstruction
In the earlier frozen formulation `OAI_SwarmL4Disk_Assemble4D.lean`, `SwarmL4ThreeLevelBase` required an ambient-open set `A₀ ⊆ N₀ k ∪ OG.obstacleWExtᶜ` containing `range B.collar.collarMap`. As proved formally in `l4Seam_openRoom_threeLevelBase_impossible` (building on Codex #3's `swarm_old_seam_not_in_open_allowed`), this is **mathematically impossible** whenever `Nonempty OG.κ`, because every point `(OG.b_W k).map p` on the outer seam lies in the closure of `outerCollarOuterHalf`, which is excluded from `N₀ k ∪ OG.obstacleWExtᶜ`.

**Resolution**: Rather than producing a vacuous `False.elim` proof of the impossible `SwarmL4CoreSurgerySeam`, `OAI_SwarmL4Seam_CrossIndexSep4D.lean` integrates directly atop Codex #3's already-compiled Item 1 (`SwarmActualRerootedThreeLevel_ST` / `swarm_exists_actual_rerooted_threeLevel`) and Codex #3's seam-relative Level-4 assembly (`SwarmRouteBLevel4Only_ST` / `swarm_level4_only_assembly`), defining `SwarmL4ActualPreOutletCap` and `SwarmL4SplitCoreSurgerySeam` with an open interior room `A_int` plus the closed collar seam `range T.collar.collarMap`, and proving `l4Seam_P1B_assembly_of_splitCoreSeam` and `l4Seam_hP1B_v3_of_splitCoreSeam` targeting the **literal frozen** `P1BSeparatedGeometricTowerAssemblyV3_v2` and `hP1B_v3`.

### 4.2 Resolved: `GL⁺(2, ℝ)` vs. `SO(4)` Framing Isotopies
As also corroborated by `OAI_SwarmTower_DualGaugeObstruction4D`, a fiberwise normal rotation `u ↦ normalRotation (u^(2q))` of nonzero even degree `2q ≠ 0` is **not** nullhomotopic inside `GL⁺(2, ℝ)` (since `π₁(GL⁺(2, ℝ)) ≅ ℤ`), so no fiber-preserving normal diffeomorphism fixing `{w = 0}` can unwind an even twist. Instead, `l4Seam_normalRotation_even_nullhomotopic` and `l4Seam_evenTwist_smooth_SO4_isotopy` construct the genuine **`C^∞` `SO(4)` quaternion isotopy** (`π₁(SO(4)) ≅ ℤ/2`) that unwinds any even twist `2q` inside 4D ambient space, paired with `l4Seam_stage3_parentGauge_oddTwist` to flip parity (`mod 2`) on any Stage-3 terminal outlet.

### 4.3 Honest Remaining Geometric Boundary (Cross-Index Level-4 Pre-Cap Batches)
`l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches` completely discharges:
- Item 1 (re-rooted 3-level towers `T k : SwarmActualRerootedThreeLevel_ST` via Codex #3's compiled `swarm_exists_actual_rerooted_threeLevel`),
- All global infinite-index control (`r`-shell finiteness, `ε_T ≤ (1/20) sepShellWidth`, 2-round even/odd shell-band reduction),
- All Level-4 kink balancing, Gram–Schmidt/Cramer collar-germ isotopy, `U_mod`/`V_t` thinning, orientation alignment, and winding extraction (`l4Seam_build_level4Only_of_preCaps`, `l4Seam_orient_and_extract_winding`, `l4Seam_actualPreOutletCap_of_zeroWinding`),
- Balanced closed dual spheres `S_bal`, parallel pushoffs, re-rooted collar push diffeomorphisms, and single-cap body-clear dual tubing (`OAI_SwarmL4Seam_BalancedDual4D.lean`).

What remains strictly isolated in the explicit finite-shell even/odd batch hypothesis `hBatches` of `l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches` is the genuine 4-manifold surgery step: constructing finite-shell batches of Level-4 pre-caps whose cores avoid BOTH all 3-level bodies/collars AND all foreign Level-4 cores in the same/adjacent `r`-shell without cross-index dual ping-pong. Specifically:
1. For arbitrary black-box disk fills `C_k` returned by `OG.one_connected_compl_eta`, two caps from distinct indices `k ≠ l` may carry nonzero algebraic cross-index intersection (`C_k · C_l ≠ 0`), which cannot be eliminated by finger moves / push-downs alone without either tubing into a mutually disjoint dual system (avoiding ping-pong cycles between `S_k` and `S_l`) or upgrading the fill construction in `OG` / Stage-2 duals to produce algebraically unlinked / body-clear initial fills.
2. Within any single index `k`, replacing Stage-1/Stage-2/Stage-3 body intersections of a Level-4 disk fill by parallel copies of `S_bal` (`l4Seam_tube_cap_into_balancedDual`) and cancelling the resulting odd/even relative Euler obstruction (`l4Seam_stage3_parentGauge_oddTwist`, `l4Seam_actualPreOutletCap_of_zeroWinding`) now has every analytic and differential-topological building block compiled and kernel-gated in `OAI_SwarmL4Seam_BalancedDual4D.lean` and `OAI_SwarmL4Seam_CrossIndexSep4D.lean`.
