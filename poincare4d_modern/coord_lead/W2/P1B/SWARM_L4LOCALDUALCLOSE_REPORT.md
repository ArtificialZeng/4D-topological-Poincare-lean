# AGY #43 Report — Frontier #5 Local Dual Close & Obstruction Audit (`OAI_SwarmL4LocalDualClose_*`)

**Agent**: AGY #43 (`gemini-4-neon-xhigh`)
**Date**: 2026-12-07
**Status**: **15 / 15 rooted kernel gates PASS** | **45 / 45 `#print axioms` clean** | **0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `instance`, 0 warnings** | **Frontier #5 NOT unconditionally closed (4 formal obstructions proved; 2 repaired chromatic seams gated)**

**Exclusive Write Domain**:
- [OAI_SwarmL4LocalDualClose_Obstructions4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_Obstructions4D.lean)
- [OAI_SwarmL4LocalDualClose_ZeroFramedDuals4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_ZeroFramedDuals4D.lean)
- [OAI_SwarmL4LocalDualClose_GaugeAndTeardrop4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_GaugeAndTeardrop4D.lean)
- [OAI_SwarmL4LocalDualClose_Assemble4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_Assemble4D.lean)
- [SWARM_L4LOCALDUALCLOSE_REPORT.md](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/coord_lead/W2/P1B/SWARM_L4LOCALDUALCLOSE_REPORT.md)

---

## Executive Summary

We executed the critical feasibility audit combining AGY #40 (`SwarmL4Finite2DObstacleSeam`), AGY #37 (`l4HR_kinkDualSphere`, `l4HR_zeroFramedSphere`, `l4HR_helixMap`, `l4HR_rechart_threeLevel`), AGY #36 (`BodyClearCaps4D`, `ThimbleTorusModel4D`), AGY #17 (`TeardropChart4D`, `Stage3CornerTorus4D`), and `OAI_SwarmL4BodyPush_{Stage3Gauge4D,SymSlit4D}` across four modular `<1000L` Lean files (3,231 lines total).

1. **Honest Status of Frontier #5 (`P1BSeparatedGeometricTowerAssemblyV3_v2`)**:
   - **Frontier #5 is NOT yet unconditionally closed.** Naive local dual tubing along a 1D guiding arc into `l4HR_kinkDualSphere` does **not** close `P1BSeparatedGeometricTowerAssemblyV3_v2` without pushing off the Stage-3 `.first` accessory thimble cap `Δ₁` or performing dynamic Casson finger moves (`kill_exterior_loops`). No `sorry` or false/vacuous lemma was asserted.

2. **Four Machine-Checked Obstructions Proved (`Obstructions4D.lean`, 829L)**:
   - **`l4HR_kinkDualSphere` hits `Δ₁` and collides concentrically**: For the resolved kink surface `{z * w = ε}`, the flat embedded `.first` accessory thimble cap `Δ₁ = {(z, z̄) : ‖z‖ ≤ √ε}` (`l4LDC_flatKinkCap`) has relative framing `e(ν Δ₁) = +1` (`l4LDC_flatKinkCap_frame_twist`). `l4HR_kinkDualSphere ε δ` intersects `Δ₁` at both poles `(0, 0, ±1)` mapping to `(0, 0)` (`l4LDC_kinkDualSphere_hits_flatKinkCap`, `l4LDC_kinkDualSphere_poles_eq_zero`), and every pair `δ₁, δ₂ > 0` collides at `(0, 0)` (`l4LDC_kinkDualSphere_concentric_collide`). By contrast, `l4HR_zeroFramedSphere δ` (`e(ν Δ₁) = 0`) avoids both `Σ₃` and `Δ₁` (`l4LDC_zeroFramedSphere_disjoint_firstCap`) and extends to a globally injective `C^∞` `e = 0` framed thickening (`l4LDC_zeroFramedSphereThick_contDiff`, `l4LDC_zeroFramedSphereThick_injOn`).
   - **Universal `D_∞ = ℤ ⋊ ℤ/2` `π₁`-obstruction for all `n = e(ν Δ₁) ≠ 0`**: In `π₁(N(Σ₃ ∪ Δ₁) \ (Σ₃ ∪ Δ₁ ∪ D₂)) = ⟨a, b, m | [a, b] = 1, [m a m⁻¹, b] = 1, [a, m_Δ] = 1, a * m_Δ^n = 1⟩` with `m_Δ = [b, m⁻¹]`, the explicit homomorphism `a ↦ (-2n, false)`, `b ↦ (1, false)`, `m ↦ (0, true)` sends `m_Δ ↦ (2, false)` and `m₂ = [m, a] ↦ (4n, false)`, so `m₂ = 1 ↔ n = 0` (`l4LDC_dihedral_meridian_nontrivial`). This obstructs both disks and `.partiallyCapped` surfaces of any genus inside `N(Σ₃ ∪ Δ₁) \ (Σ₃ ∪ Δ₁ ∪ D₂)` whenever `n ≠ 0` (`l4LDC_no_partiallyCapped_fill_of_nontrivial`) — diagnosing why AGY #36's unfinished `OAI_SwarmL4DualElim_ThimbleContract4D.lean` (arbitrary `twist`) is false for `deg(twist) ≠ 0` (also noted to contain `exact absurd rfl (by trivial)` at lines 1459-1467).
   - **`A_4` obstruction even with immersed balanced 2-kink Level-4 caps (`n = ±1`)**: Adding the parallel-pushoff relation `b = [m₂⁻¹, c₁] * [c₂, m₂]` of an immersed 2-kink balanced Level-4 cap `D_l` still admits an explicit representation into `A_4 ⊂ Equiv.Perm (Fin 4)` (`m = (0 1 2)`, `b = (0 1)(2 3)`, `m_Δ = a = (0 3)(1 2)`, `c₁ = m`, `c₂ = m⁻¹`) for both `n = +1` and `n = -1` with `m₂ = (0 1)(2 3) ≠ 1` (`l4LDC_alt4_immersedCap_meridian_nontrivial`). Conversely, any of `b = 1`, `n = 0`, `m_Δ = 1`, `m = 1` (`S_bal`-tubing), or `Commute m a` (Casson finger move on `fsCornerTorus`) forces `m₂ = 1` (`l4LDC_meridian_trivial_dichotomy`).
   - **Fixed-`T` odd Stage-3 gauge parity bug in AGY #40's `SwarmL4Finite2DObstacleSeam`**: Every `SwarmL4SinglePreOutletCap T t` has strictly even normal-block winding `2 ∣ w` (`l4LDC_singlePreOutletCap_winding_even`), because its kink adjustment `N = 2 * (frameOrientSign4D * (-discSelfInterSignSum))` is even. Because `SwarmL4Finite2DObstacleSeam` universally quantifies over `T` and demands `SwarmL4SingleIndexPreCarrierOn (T k) ε_T` on that exact unmodified `T k`, shifting a Stage-3 `.second` terminal by an odd `swarmNormalGauge` (`2q + 1`) flips parity (`l4LDC_normalTwist_shifts_winding`, `l4LDC_odd_twist_not_even`).

3. **Positive Geometric Constructions & Repaired Frontier #5 Seams (`ZeroFramedDuals4D`, `GaugeAndTeardrop4D`, `Assemble4D`)**:
   - **True `n = 0` (`twist = 1`) dual-sphere family**: Constructed `C^∞` injective stereographically punctured meridian disks `l4LDC_modelZeroFramedMeridianDisk` and the 5-zone embedded concentric zero-framed thimble dual 2-sphere family `l4LDC_thimbleDualSphere_family` (0 self-intersections, pairwise disjoint, avoiding `Σ₃ ∪ Δ₁`, meeting `.second` collar `D₂` uniquely at `(1, 0, 0)`, paired with `SwarmL4BodyClearDiskFamily` in `l4LDC_bodyClear_guideArcs_and_concentricDuals`).
   - **Base-carrier-preserving arbitrary-integer re-charting, teardrop clearance & corner tori**: Exported `l4LDC_stage3_cancelFrames_preserving_baseCarrier` (cancels even OR odd winding with zero spin hypothesis while preserving `l4CrossBaseCarrier`), `l4LDC_rechart_threeLevel_baseCarrier_eq`, cast-free `l4LDC_transport_singlePreOutletCap`, explicit symmetric kink teardrop parameters `l4LDC_exists_symmetricKinkTeardrop_params` (both `σ = true/false`, triple disjointness), `l4LDC_stage3_with_outletDisks_of_posCol1Det`, and pushed-forward corner tori `l4LDC_rerooted_stage3_cornerTori` + `l4LDC_cornerTorus_killsMeridian_of_commute`.
   - **Two repaired Frontier #5 chromatic seams & strong-induction crossing eliminator**: Exported `SwarmL4RechartableFinite2DSeam` (repairing AGY #40's fixed-`T` odd-gauge obstruction), `l4LDC_eliminate_all_finiteCrossings` (strong-induction crossing elimination allowing new self-intersections), `SwarmL4MeridianLiftChromaticSeam` (modeling OAI's `LiftsMeridians` invariant across 3 chromatic rounds), literal reductions into frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` and `hP1B_v3`, and the unified unconditional bundle `swarm_l4LocalDualClose_unconditional_certificate`.

---

## 1. Build, Cleanliness & Artifact Verification

- **Build command** (per module, outputting into `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/`):
  ```sh
  zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_<Part>.lean
  ```
- **Build result**: `exit=0` on all 4 modules, **0 errors**, **0 warnings**.
- **Dependency chain**: `Obstructions4D` -> `{ZeroFramedDuals4D, GaugeAndTeardrop4D}` -> `Assemble4D`.
- **Forbidden-token audit** (comment-stripped source across all 4 `.lean` files, excluding `#print axioms`):
  - `sorry`: `0`
  - `admit`: `0`
  - `axiom` declarations: `0`
  - `unsafe`: `0`
  - `partial def`: `0`
  - `implemented_by` / `@[extern]` / `@[csimp]` / `dbg_trace`: `0`
  - `native_decide`: `0`
  - `instance` declarations (incl. `local`, `scoped`, anonymous): `0`
  - `class` declarations: `0`
  - Legacy `OAI_SwarmTower_BodyStages4D` imports/references: `0`
  - `set_option`: strictly `set_option autoImplicit false` (1 per module; lines 56, 34, 46, 52).
- **Write-domain audit**: `git diff --name-only` and `git diff --cached --name-only` are both completely empty (zero edits to any tracked, sibling, `Accept/*`, `Close*`, `sources/`, or frozen file).

| Artifact | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_Obstructions4D.lean` | 829 | 47,366 | `85de116937ad24b2a8411764e84e366b2cfbc29b367733a4349fc9a459fe3dac` |
| `Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_ZeroFramedDuals4D.lean` | 998 | 60,977 | `12bae4e7caa976c5500a81e31396f725efe765feb770e09710195f744a9ad1c6` |
| `Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_GaugeAndTeardrop4D.lean` | 442 | 26,793 | `ad6635d279f46398351676d6ed8b185be840ba738988da3f19acb415e8514247` |
| `Poincare4DModern/Core/OAI_SwarmL4LocalDualClose_Assemble4D.lean` | 962 | 64,192 | `198cb95568a7d7fd04411f2dd314b9587b3854a82fd832654e101bd23819796a` |
| **Total `.lean`** | **3,231** | **199,328** | — |
| `Poincare4DModern/Accept/.direct/.../OAI_SwarmL4LocalDualClose_Obstructions4D.olean` | — | 2,138,736 | `a248810eb468c5e580dac3bdabfd4445a42e4dc5faf31ca09093a2ee0e3099e6` |
| `Poincare4DModern/Accept/.direct/.../OAI_SwarmL4LocalDualClose_ZeroFramedDuals4D.olean` | — | 3,990,096 | `1740d4172174ecd279a24c83cf343315955ae91d01e8a06b14a9c4fe099f25fb` |
| `Poincare4DModern/Accept/.direct/.../OAI_SwarmL4LocalDualClose_GaugeAndTeardrop4D.olean` | — | 1,045,056 | `f7f864cd4c3aba019dacb4058b0da6bb6a4dd970dbb2d1bad87a63384019d64c` |
| `Poincare4DModern/Accept/.direct/.../OAI_SwarmL4LocalDualClose_Assemble4D.olean` | — | 2,812,336 | `7097cc29c0d1c204191bcef0529667febce476001d5beb25b04f3220c93f7ee0` |
| **Total `.olean`** | — | **9,986,224** | — |

### Imported Modules (hot `.direct` `.olean`s only)
- `Obstructions4D`: `OAI_SwarmL4HeightRaise_ObstructionAndHelix4D`, `OAI_SwarmL4SingleSeal_ObstructionAndReduce4D`, `OAI_SwarmL4BodyPush_Stage3Gauge4D`
- `ZeroFramedDuals4D`: `OAI_SwarmL4LocalDualClose_Obstructions4D`, `OAI_SwarmL4DualElim_ThimbleTorusModel4D`, `OAI_SwarmL4DualElim_BodyClearCaps4D`, `OAI_SwarmL4HeightRaise_LocalDuals4D`
- `GaugeAndTeardrop4D`: `OAI_SwarmL4LocalDualClose_Obstructions4D`, `OAI_SwarmTower_FinalSeal_TeardropChart4D`, `OAI_SwarmL4BodyPush_SymSlit4D`, `OAI_SwarmTower_FinalSeal_Stage3CornerTorus4D`, `OAI_SwarmL4HeightRaise_CapSeparation4D`
- `Assemble4D`: `OAI_SwarmL4LocalDualClose_ZeroFramedDuals4D`, `OAI_SwarmL4LocalDualClose_GaugeAndTeardrop4D`, `OAI_SwarmL4HeightRaise_Assemble4D`

---

## 2. Rooted Kernel Gate Verification (15 / 15 Passed)

All 15 flagship declarations passed `GATE_SCRATCH=/tmp/gate_l4localdualclose/g<N> bash coord_lead/tools/gate_file.sh <file> <FullTheoremName> Poincare4DModern/Accept/.direct` with **0 warnings/errors across all 15 logs**:

| # | Module | Rooted Theorem (`Poincare4DModern.Core.*`) | Visited Decls | Axioms | `sorryAx_reached` | `unknown` / `unsafe_or_partial` | Exit |
| :-: | :--- | :--- | ---: | :--- | :---: | :---: | :-: |
| 1 | `Obstructions4D` | `l4LDC_kinkDualSphere_hits_flatKinkCap` | 18,367 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 2 | `Obstructions4D` | `l4LDC_zeroFramedSphereThick_injOn` | 18,248 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 3 | `Obstructions4D` | `l4LDC_dihedral_meridian_nontrivial` | 12,058 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 4 | `Obstructions4D` | `l4LDC_alt4_immersedCap_meridian_nontrivial` | 5,305 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 5 | `Obstructions4D` | `l4LDC_singlePreOutletCap_winding_even` | 51,991 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 6 | `ZeroFramedDuals4D` | `l4LDC_thimbleDualSphere_family` | 31,625 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 7 | `ZeroFramedDuals4D` | `l4LDC_bodyClear_guideArcs_and_concentricDuals` | 52,135 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 8 | `GaugeAndTeardrop4D` | `l4LDC_stage3_cancelFrames_preserving_baseCarrier` | 52,328 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 9 | `GaugeAndTeardrop4D` | `l4LDC_exists_symmetricKinkTeardrop_params` | 48,086 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 10 | `GaugeAndTeardrop4D` | `l4LDC_rerooted_stage3_cornerTori` | 51,736 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 11 | `Assemble4D` | `l4LDC_p1b_tower_v2_of_rechartableFinite2D` | 70,316 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 12 | `Assemble4D` | `l4LDC_hP1B_v3_of_rechartableFinite2D` | 84,082 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 13 | `Assemble4D` | `l4LDC_p1b_tower_v2_of_meridianLiftChromatic` | 70,294 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 14 | `Assemble4D` | `l4LDC_hP1B_v3_of_meridianLiftChromatic` | 84,060 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 15 | `Assemble4D` | `swarm_l4LocalDualClose_unconditional_certificate` | 70,437 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |

---

## 3. Complete 45-Theorem `#print axioms` Inventory

Every `#print axioms` line across all four modules was verified directly from the compiler output (`bad=[]`, all strictly subsets of `[propext, Classical.choice, Quot.sound]`):

### Module 1: `OAI_SwarmL4LocalDualClose_Obstructions4D.lean` (16 checked)
- **Section 1 — Local handle dual 2-sphere contact audit**:
  - `l4LDC_flatKinkCap_inter_kink` (L86)
  - `l4LDC_flatKinkCap_frame_twist` (L115)
  - `l4LDC_kinkDualSphere_hits_flatKinkCap` (L139)
  - `l4LDC_kinkDualSphere_poles_eq_zero` (L173)
  - `l4LDC_kinkDualSphere_concentric_collide` (L204)
  - `l4LDC_zeroFramedSphere_disjoint_firstCap` (L216)
  - `l4LDC_zeroFramedSphereThick_contDiff` (L239)
  - `l4LDC_zeroFramedSphereThick_injOn` (L263)
- **Section 2 — Non-abelian `π₁` obstructions (`D_∞` and `A_4`) & 5-way positive dichotomy**:
  - `l4LDC_dihedral_meridian_nontrivial` (L360)
  - `l4LDC_no_partiallyCapped_fill_of_nontrivial` (L388)
  - `l4LDC_alt4_immersedCap_meridian_nontrivial` (L408)
  - `l4LDC_meridian_trivial_dichotomy` (L456)
- **Section 3 — Fixed-`T` odd Stage-3 gauge parity obstruction**:
  - `l4LDC_angleLift_winding_unique` (L533)
  - `l4LDC_normalTwist_shifts_winding` (L685)
  - `l4LDC_singlePreOutletCap_winding_even` (L737)
  - `l4LDC_odd_twist_not_even` (L804)

*(Supporting definitions/lemmas: `l4LDC_flatKinkCap`, `l4LDC_zeroFramedSphereThick`, `l4LDC_zeroFramedSphereThick_zero`, `l4DihMul`, `l4DihOne`, `l4DihInv`, `l4DihComm`, `l4DihTransPow`, `l4Dih_mul_assoc`, `l4Dih_one_mul`, `l4Dih_inv_mul`, `l4Dih_mul_inv`, `l4Dih_mul_one`.)*

### Module 2: `OAI_SwarmL4LocalDualClose_ZeroFramedDuals4D.lean` (12 checked)
- **Section 1 — Global `C^∞` injective stereographic puncturing**:
  - `l4LDC_stereoInvRaw_contDiff` (L123)
  - `l4LDC_stereoInv_injective` (L148)
  - `l4LDC_modelZeroFramedMeridianDisk_properties` (L180)
  - `l4LDC_modelZeroFramedMeridianDisk_disjoint_concentric` (L204)
- **Section 2 — 5-zone embedded concentric zero-framed thimble dual 2-spheres (`twist = 1`)**:
  - `l4LDC_thimbleDualTorus_norm_eq` (L315)
  - `l4LDC_thimbleDualTorus_subset_box` (L328)
  - `l4LDC_thimbleDualTorus_disjoint_models` (L341)
  - `l4LDC_thimbleDualTorus_unique_secondHit` (L355)
  - `l4LDC_thimbleDualTorus_injOn` (L382)
  - `l4LDC_thimbleDualSphere_continuous` (L550)
  - `l4LDC_thimbleDualSphere_family` (L633)
- **Section 3 — Integration with AGY #36's `BodyClearCaps4D`**:
  - `l4LDC_bodyClear_guideArcs_and_concentricDuals` (L888)

*(Supporting definitions/lemmas: `l4LDC_stereoInvRaw`, `l4LDC_stereoInvRaw_mem_sphere`, `l4LDC_stereoInv`, `l4LDC_stereoInv_continuous`, `l4LDC_stereoInv_fst_lt_one`, `l4LDC_modelZeroFramedMeridianDisk`, `l4LDC_phiSlide`, `l4LDC_psiAngle`, `l4LDC_thimbleDualTorus`, `l4LDC_thimbleDualCapPos`, `l4LDC_thimbleDualCapNeg`, `l4LDC_thimbleDualSphere`, `l4LDC_thimbleDualSphere_cap_mem`.)*

### Module 3: `OAI_SwarmL4LocalDualClose_GaugeAndTeardrop4D.lean` (9 checked)
- **Section 1 — Base-carrier-preserving re-charting & arbitrary-integer frame cancellation**:
  - `l4LDC_baseCarrier_eq_of_rechart` (L69)
  - `l4LDC_stage3_cancelFrames_preserving_baseCarrier` (L83)
  - `l4LDC_rechart_threeLevel_baseCarrier_eq` (L123)
  - `l4LDC_winding_family_even_plus_parity` (L144)
  - `l4LDC_transport_singlePreOutletCap` (L154)
- **Section 2 — Symmetric kink teardrop clearance & outlet-disk stage builder**:
  - `l4LDC_exists_symmetricKinkTeardrop_params` (L240)
  - `l4LDC_stage3_with_outletDisks_of_posCol1Det` (L270)
- **Section 3 — Pushed-forward Stage-3 corner tori**:
  - `l4LDC_rerooted_stage3_cornerTori` (L336)
  - `l4LDC_cornerTorus_killsMeridian_of_commute` (L420)

### Module 4: `OAI_SwarmL4LocalDualClose_Assemble4D.lean` (8 checked)
- **Section 1 — Re-chartable 3-color chromatic shell engine (`SwarmL4RechartableFinite2DSeam`, L491)**:
  - `l4LDC_global_separation_of_rechartableFinite2D` (L77)
  - `l4LDC_p1b_tower_v2_of_rechartableFinite2D` (L558)
  - `l4LDC_hP1B_v3_of_rechartableFinite2D` (L582)
  - `l4LDC_p1b_tower_v2_via_singleSeal_compat` (L593)
- **Section 2 — Strong-induction finite-crossing local-dual eliminator**:
  - `l4LDC_eliminate_all_finiteCrossings` (L610)
- **Section 3 — Meridian-lift chromatic shell engine (`SwarmL4MeridianLiftChromaticSeam`, L727)**:
  - `l4LDC_p1b_tower_v2_of_meridianLiftChromatic` (L787)
  - `l4LDC_hP1B_v3_of_meridianLiftChromatic` (L901)
- **Section 4 — Unified unconditional deliverables certificate**:
  - `swarm_l4LocalDualClose_unconditional_certificate` (L922)

---

## 4. Remaining Mathematical Boundary to Close Frontier #5 Unconditionally

Our formal dichotomy (`l4LDC_meridian_trivial_dichotomy`) pinpoints the exact five algebraic ways to kill the Level-4 meridian `m₂ = [m, a]` inside a Stage-3 resolved-kink neighborhood `N(Σ₃ ∪ Δ₁)`:

| Mechanism | Algebraic Condition | Status |
| :--- | :--- | :--- |
| Static local dual inside `N(Σ₃ ∪ Δ₁)` for resolved kink (`n = ±1`) | `n = 0` fails (`m₂ = (4n, false) ≠ 1` in `D_∞`) | **Formally obstructed** (`l4LDC_dihedral_meridian_nontrivial`) |
| Static local dual using immersed 2-kink balanced `D_l` (`n = ±1`) | `b = [m₂⁻¹, c₁] * [c₂, m₂]` still gives `m₂ ≠ 1` in `A_4` | **Formally obstructed** (`l4LDC_alt4_immersedCap_meridian_nontrivial`) |
| Zero-framed handle (`n = 0`, `twist = 1`) | `n = 0` -> `m₂ = 1` | **Formally solved** (`l4LDC_thimbleDualSphere_family`) |
| Global dual sphere tubing (`S_bal`) without cap-dual linking | `m = 1` -> `m₂ = 1` | Works if upstream `C_i ∩ S_bal l = ∅` (Route A below) |
| Dynamic Casson finger moves on Stage-3 corner tori (`fsCornerTorus`) | `Commute m a` -> `m₂ = 1` | **True unconditional manifold route** (`SwarmL4MeridianLiftChromaticSeam`, Route B below) |

### Sound Paths to Close `P1BSeparatedGeometricTowerAssemblyV3_v2`
1. **Primary Unconditional Route — Discharge `SwarmL4MeridianLiftChromaticSeam` via Casson Finger Moves**:
   - Mirror `vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/{CornerTori,TorusDisks,SimultaneousFillings,ResolveDisks}.lean`: maintain `LiftsMeridians` across the 3 mod-3 chromatic rounds by pushing intersections off earlier caps via **Casson's Finger Move Lemma (`kill_exterior_loops`)** on the pushed-forward Stage-3 corner tori (`l4LDC_rerooted_stage3_cornerTori`, `l4LDC_cornerTorus_killsMeridian_of_commute`), allowing active disks to deform by `RelativeDiskPerturbation` (so frozen `V3BalancedCoreCaps_v2` needs NO `Q.dual`-linking assumption).
   - Port those `complexTwoSpace` handle/filling lemmas to general smooth 4-manifolds `M` with two-scale `(δ_out, η_fill, ε₁, ε_T)` control, paired with single/multi-kink `.second` outlet disk realization (`l4LDC_stage3_with_outletDisks_of_posCol1Det`) and base-carrier-preserving odd/even frame cancellation (`l4LDC_stage3_cancelFrames_preserving_baseCarrier`).
2. **Alternative Strengthened-Handoff / Zero-Linking Route — Discharge `SwarmL4RechartableFinite2DSeam`**:
   - If Level-4 fills (or the upstream `P1BGeometricHandoffV3` / `V3BalancedCoreCaps_v2` cap producer) satisfy `C_i ∩ S_bal l = ∅` (zero meridian linking with `Q.dual l`), `S_bal`-tubing kills `m = 1` with zero cross-cap dual ping-pong, directly feeding `l4LDC_eliminate_all_finiteCrossings` and `l4LDC_stage3_cancelFrames_preserving_baseCarrier` into `l4LDC_p1b_tower_v2_of_rechartableFinite2D`.
3. **Note on `OAI_SwarmL4DualElim_ThimbleContract4D.lean`**:
   - Do not build on its arbitrary-`twist` claim; for `deg(twist) ≠ 0`, `l4LDC_dihedral_meridian_nontrivial` proves the meridian is nontrivial in `π₁`, and for `twist = 1`, `l4LDC_thimbleDualSphere_family` already provides a complete, embedded, 0-`sorry`, kernel-gated construction.
