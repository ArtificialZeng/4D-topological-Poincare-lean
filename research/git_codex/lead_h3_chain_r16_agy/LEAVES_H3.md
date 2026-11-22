# LEAVES_H3.md — Complete H3 Leaf Ledger & Minimal Active Instance

> Original theorem `poincare_4d_topological` is INCOMPLETE. All proved modules in this scope live under `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_h3_chain_r16_agy/source/` (prefix `H3X`). `F:n` refers to `/Users/zeng/Lean4D-worktrees/integration/research/sources/freedman1982.txt`.

## 1. Upstream H2 & Export Leaves Consumed by H3

| Leaf | Exact Lean Name / Type | Status | Owner / Waits For | Inhabitant Status | Freedman |
|---|---|---|---|---|---|
| H2 Frame | `H2F.H2LeavesAtR2 O labels` (`∃ F checked, C3TargetR2 (blueprintR2 F checked)`) | OPEN (20 frame checks; `E1SelectionR2` PROVED) | H2 (`lead_h2_frame_r16`) | NONE on actual anchor | F:3557–3731 |
| `MIDDLE` | `H345.MiddleLeaf B := H2R5.middleLevelRegularTarget B` | OPEN | H2 export | NONE | F:3680–3682 |
| `INIT` | `H345.InitLeaf B := (B.core.raw.Bhandles 0).three = 0` | **PROVED** (`H345.initLeaf_of_h2_checks`) | H2 | Conditional on `H2Read` | F:3518–3521, 3614–3621 |
| `FLOW` | `H345.FlowLeaf B := Nonempty (H3.FlowExportR3 B)` | OPEN | H2 export | NONE | F:3637–3640, 3766–3767, 3822–3825 |
| `SUPPORT` | `H345.R3.SupportLeaf J := IncidenceSupportR4 ... J.cellular.inc` | OPEN | H2 export | NONE | F:3607–3609, 3863–3868 |
| `PAIRS` | `H345.R3.PairsLeaf J := ∀ i, Nonempty (PairCompatibilityR4 J.cellular i)` | **PROVED** (`H345.pairCompatibility_of_support` from `SUPPORT`) | H2 export | Conditional on `SUPPORT` | F:3633–3640, 3854–3873 |
| `ORBITS` | `H345.R3.OrbitsLeaf J` | OPEN | H2 export | NONE | F:3822–3825, 3871–3873 |
| `IDENT` | `H345.R3.IdentLeaf J := J.cellular.Identified J.flow.flow` | OPEN | H2 export | NONE | F:3766–3767, 3871–3873 |
| `COMPARE` | `H345.CharacteristicCompareLeaf` (`CompareTargetR2`) | **CONFLICTED / DROPPED in R3** (`H345.R2.joint_compare_has_no_handles`) | H2 export / Master frame | **EMPTY** with `acyclic` on any handle | F:3614–3621 |

## 2. H3b Leaves (Exchanged Nonsingularity)

| Leaf | Exact Lean Name / Type | Status | Owner / Waits For | Inhabitant Status | Freedman |
|---|---|---|---|---|---|
| B1c / R4-EXCISION | `H3.excisionR4 : CellularExportR4 Bc → G.toR3.Excision` | **PROVED** (`H3AssemblyR4.lean`) | H3 (done) | Conditional on `CellularExportR4` (non-vacuous on 4-handle `I₂` model) | F:3866–3870 |
| H3b Assembly | `H345.R3.h3b_of_export : ExportChecks J → H3bTargetR3 C.blueprint J.flow` | **PROVED** (`H345JointR3.lean`) | H3 (done; awaits H2 export `SUPPORT` + `IDENT`) | Conditional on `ExportChecks` | F:3854–3873 |

## 3. H3c Leaves (Handle Passes — T2)

| Leaf | Exact Lean Name / Type | Status | Owner / Waits For | Inhabitant Status | Freedman |
|---|---|---|---|---|---|
| C1 | `H3.passNormalForm_iff`, `H3.passNormalForm_of_nonsingular` | **PROVED** (`H3Assembly.lean`) | H3 (done) | **NON-VACUOUS** (pure `ℤ`-linear algebra) | F:3843 |
| C2 | `H3X.C2.exists_elemOps_eq : ∀ e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ), ∃ ops : List (ElemOp n), evalOps ops = e` | **PROVED** (`H3XC2Ops.lean`, `H3XC2Gen.lean`) | H3 (done) | **NON-VACUOUS** (`testGL2_generated` on `[[2,1],[1,1]]`) | F:3843 |
| C3-Swap | `H3X.Passes.reindexRelative23`, `reindexExportR21`, `PassState.applySwap` | **PROVED** (`H3XC4Algebra.lean`, `H3XC3State.lean`) | H3 (done) | Conditional on `CanonicalMiddleR5` | F:3843 |
| C3-Lift | `H3X.Passes.InitialTransverseLiftLeaf M i` (`StandardTransversePointR2 (T.M1 i) → StandardTransversePointR2 (T.M2 i)`) | OPEN (topological invariance of domain in `SmoothFourPiece`) | H3 / smooth manifold library | NONE on actual `M` | F:3826–3840 |
| C3-InitNeg | `H3X.Passes.InitialJointNegligibleLeaf M i` (`Pi1Negligible (T.M2 i) (origD ∪ A)`) | OPEN | H3 / H3a (`A_negligible`, `D_negligible`, `firstDeath`) | NONE on actual `M` | F:3830–3833, 3846–3852 |
| C3-SignFlip | `H3X.Passes.OneSignFlipStep M i` (negate one 3-handle `k` in `Relative23 (X i)` + `PresentationExportR21` + oriented `passedD`) | OPEN (geometric triad orientation reversal) | Triad supplier (`lead_triad_contract_r51`) / H3c | NONE on actual `M` | F:3843 |
| C3-Slide | `H3X.Passes.OneSlideStep M i` (band-sum 3-handle `k₁` over `k₂`, `±1`, along a clean arc in `(Xhandles i).middle` off `A` and pushed B collars) | OPEN (geometric 3-handle slide in `X_i`) | Triad supplier + H3c | NONE on actual `M` | F:3843 |
| C4-Algebra | `exists_positive_hit_of_sum_one`, `card_eq_two_mul_pos_of_sum_zero`, `even_card_of_sum_zero`, `coefficient_comparison_of_entrywise`, `postPass_entry_eq_delta`, `postPass_excess_sum_zero_matched` | **PROVED** (`H3XC4Algebra.lean`) | H3 (done) | **NON-VACUOUS** (`test_exists_pos_three`, `test_even_two_excess`) | F:3843 |
| H3c Assembly (R5) | `H3X.Passes.canonicalPassR5_of_c3_leaves` (reduces `CanonicalPassR5 M` to the 4 named C3 geometric leaves above) | **PROVED reduction** (`H3XC3Assemble.lean`) | Awaits C3-Lift, C3-InitNeg, C3-SignFlip, C3-Slide | Conditional on `CanonicalMiddleR5` + `AugmentedNonsingular` | F:3843 |
| H3c Zero-Handles | `H3X.AuditT1.h3cTargetR4_of_zero_handles`, `H3X.NonVacuity.h3cTargetR5_of_zero_handles` | **PROVED** (`H3XAuditT1.lean`, `H3XNonVacuity.lean`) | H3 (done) | Conditional on `∀ i, X.three = 0` | — |

## 4. H3a Leaves (Middle Phase & B Towers — T3, on Named `T : RawMiddle B.core`)

All H3a leaves below are typed on ONE fixed canonical witness `(C : H2Read O labels, J : H345.R3.ExportDraft C.blueprint, T : RawMiddle C.blueprint.core)` in `H3XReduction.lean`.

| Leaf | Exact Lean Name / Type | Status | Owner / Waits For | Inhabitant Status | Freedman |
|---|---|---|---|---|---|
| A1 | `H3aLevelsLeaf B F T`: `SlabLevelsR2 T` + constant `F.flow.height` on `N i 7`, `M1 i`, `M2 i` | OPEN | H2 (`slabConventionR21`, `SevenDeath`, `FLOW`) + H3a | NONE | F:3768–3778, 3825, 3846–3852 |
| A2 + A3 + A4 + A5 + T-shrink | `H3aBSystemLeaf B F T L`: `BSystemR2 T L i` (Lemma 10.2 duals, Lemma 10.1 Casson moves in `N^{1/7}` with `N7` confinement, Theorem 10.1 B towers in `N¹` with `towers_off_sheets` + `OrientedSheets` + `TowerCoverage` + `Pi1Negligible`) | OPEN | **Rows 3–4 contract** (`lead_row34_contract_r3/LEAVES_R3.md`: `lemma31MovesTarget`, `geometricDualNegligibleTarget`, `towerNeighbourhoodTarget`, `graftTarget`, `graftPi1Target`, `cleanCollarStrong`, `triangularStageTarget`, `addendumFiveTarget`, `addendumSevenTarget`) + H3a | NONE | F:3771–3814 |
| A6 + A11 | `H3aKSystemLeaf B F T L bsys`: `KSourceR2`, `KIsSurgery`, `KFlow`, `MinusThreads`, `XFlow`, `DirectFlowR3`, `XDisjointR3` | OPEN | H2 (`FLOW`) + H3a | NONE | F:3821–3838 |
| A0 + A7 + A8 | `H3aXSystemLeaf B F T minus`: `XCertificateR2 T minus i` (`AugmentedOrientation`, `transverse`, `honest_block`, `A_negligible`, `D_negligible`, pushes/disjointness) + `orient.Agrees` | OPEN | H2 (`MIDDLE`, `FLOW`) + H3a | NONE | F:3826–3841 |
| A-R5-BFrames | `H3aBTowerSeamLeaf B F T a`: `BsourceFrame`, `BtargetFrame`, `Battachment`, `Bshadows_disjoint`, `plus_pushed`, `minusRequest`, `minus_attachment`, `minus_pushed`, `origD_off_*_collar`, `casson_N7_shell/boundary` | OPEN | **Rows 3–4 contract** (`cleanCollarStrong`, `embeddedShadowStrong`, `collarCorrectionTarget`) + **Row 10** (`R10F.Corrected.Leaves` / Theorem 5.1 interface compatibility) + H3a | NONE | F:3777–3781, 3875–3881 |

## 5. H3d Leaves (Post-Pass X Towers & Requests — T3, on Named `(M, Ps)`)

| Leaf | Exact Lean Name / Type | Status | Owner / Waits For | Inhabitant Status | Freedman |
|---|---|---|---|---|---|
| D1 + D2 + D3 + D5 + T-shrink | `H3dXTowerLeaf M Ps`: `PostPassTowers Ps.N Ps.C` (uses `T.firstDeath` killing `π₁(M¹)` in `M⁸` for `ℤ[π₁]` Kronecker pairing, D1), `Xprotected`, `Xradius`, `negligible`, `X_off_D/A/plus/minus`, `Xshadow_*` | OPEN | **Rows 3–4 contract** (same Theorem 10.1 supplier as A4: `lemma31MovesTarget`, `towerNeighbourhoodTarget`, `graftTarget`, `cleanCollarStrong`, `triangularStageTarget`, `addendumFiveTarget`, `addendumSevenTarget`) | NONE | F:3846–3853, 3875–3876 |
| D4 | `H3X.R5.requestFamilyOfR5` (constructs `RequestFamily` from `M` + `D`) | **PROVED** (`H3XStatementsR5.lean`) | H3 (done; consumes `M`'s `N7/M1/M2` height constancy) | Conditional on `CanonicalMiddleR5`, `CanonicalPassR5`, `CanonicalTowersR5` | F:3875–3878 |
| D6 | `not_moved` (`sourceFrame := targetFrame`) & `same_height` (`rfl` via `M.M2_height`) | **PROVED** (`H3XStatementsR5.lean`, `H3XReduction.lean`) | H3 (done) | **NON-VACUOUS** (definitional `rfl`) | F:3880 |
| D7 | `H3dCollarCleanLeaf M Ps X`: `X_off_plus_collar`, `X_off_minus_collar`, `Xshadow_off_plus_collar`, `Xshadow_off_minus_collar` | OPEN | H3d (remaining half of `CollarOff`; `N.descending` and `origD` halves already discharged by `Ps` and `M`) | NONE | F:3851–3853, 3878–3881 |
| H3d Zero-Handles | `H3X.AuditT1.h3dTargetR4_of_zero_handles`, `H3X.NonVacuity.h3dTargetR5_of_zero_handles` | **PROVED** (`H3XAuditT1.lean`, `H3XNonVacuity.lean`) | H3 (done) | Conditional on `∀ i, X.three = 0` | — |
| Master H3 Reduction | `H3X.Reduction.h3Target_of_named_leaves`: ONE canonical witness `T : RawMiddle C.blueprint.core` + H2 `ExportChecks J` + named H3a/H3c/H3d leaves ⇒ `PackageR3 C.blueprint J.flow` (with `p.T = T`) ∧ `H345.R2.CassonExtensionLeaf p` | **PROVED reduction** (`H3XReduction.lean`) | Awaits **11 named open H3 geometric leaves** (**5 H3a + 4 H3c + 2 H3d**) + H2 frame & 5 H2 export leaves | Conditional on named leaves | F:3761–3883 |

> **Downstream Row 10 (Theorem 5.1) ownership note**: H3 does NOT prove Theorem 5.1; H3 outputs `PackageR3` (frames, `RequestFamily`, `minusRequest`, `plus_pushed`/`minus_pushed` collars) which Row 10 (`R10F.Corrected.Leaves`, `R10F.Corrected.row10Target_of_leaves`, `H345.R2.H4Read`) consumes via `CorrectedRequestRead` to thread topological 2-handles through the towers of `T.Bconstructed` and `X.XT`.

## 6. Smallest ACTUAL Non-Trivial Instance of H3 (Positive Successor B Tower Count)

Row 11 (`R11F.actualActiveReturns_iff`, `R11FCanonical.lean:48–59`) requires an anchored H3 package with `∃ i, 0 < (p.toR3.T.Bconstructed (i+1)).count`.

### 6.1 Mandatory Constraints Forced by Frozen Contracts
1. **No COMPARE conflict**: Must live under `H345LeavesR3` (no `CompareTargetR2`), because `H345.R2.certificate_no_active_b` proves `(T.Bconstructed i).count = 0` for all `i` under `H345CertificateR2`.
2. **Initial empty**: `H345.initLeaf_of_h2_checks` + `H3.B0_tower_countR4` force `(Bhandles 0).three = 0` and `(T.Bconstructed 0).count = 0`.
3. **Slab count**: `SlabLevelsR2` forces `5 ≤ B.raw.slabCount` (actual `H2F.blueprintR2` has `slabCount = 6`).
4. **Tower coverage**: `(T.Bconstructed 1).count ≥ 1` forces `Nat.card (SheetEvent d a) = 2 * count ≥ 2` (`H3.TowerCoverage.card_events`), which forces `(Bhandles 1).three ≥ 1` AND `(Bhandles 1).two ≥ 1`.
5. **Exchanged handle-count identity** (`H3.count_identityR2`):
   `(Xhandles i).three = (Xhandles i).two + (Bhandles i).two + (Bhandles (i+1)).three`
   - At `i = 0`: `(Xhandles 0).three ≥ (Bhandles 1).three ≥ 1`.
   - At `i = 1`: `(Xhandles 1).three ≥ (Bhandles 1).two ≥ 1`.

### 6.2 Exact Minimal 4-Handle Active Profile (Strict Minimum)

| Chunk `i` | `B_i` `(two, three)` | `X_i` `(two, three)` | `B` towers `(Bconstructed i).count` | `X` towers `(XT i).count` | Augmented matrix at `M¹_i` |
|---|---|---|---|---|---|
| `i = 0` (even) | `(0, 0)` | `(0, 1)` | `0` | `0` | `1 × 1` (`D⁰_0` vs `K⁻_1`): `[+1]` |
| `i = 1` (odd) | `(1, 1)` (`boundary = 0`, 2 opposite-sign hits of `d_0 ∩ a_0`) | `(0, 1)` | **`1`** (1 unary 6-stage Casson tower `T_0`) | `0` | `1 × 1` (`D¹_0` vs `K⁺_1`): `[+1]` |
| `i ≥ 2` | `(0, 0)` | `(0, 0)` | `0` | `0` | `0 × 0` |

- **Total handles in all of `W`**: **4 handles** (`hX3 0 0`, `hB3 1 0`, `hB2 1 0`, `hX3 1 0`) — provably the strict minimum (`B₁.three ≥ 1`, `B₁.two ≥ 1`, `X₀.three ≥ 1`, `X₁.three ≥ 1`).
- **Tower tree**: unary 6-stage `LevelTree` with `NoTerminalVertices` (1 kink per stage; inhabited by `R4NonVacuity.unary_explicit_data_nonempty`).
- **Active Row 11 slot**: `i = 0`, `j = 0 : Fin (T.Bconstructed 1).count` gives `a.minus.thread 0 0` in `M¹_0` and `T.Bthread 1 0` in `M¹_1` (two copies of the same tower `T_0`, satisfying `two_returns_same_towerR3 0 0`).
- **Algebraic consistency with `CellularExportR4`**: Flow-direction 3-cells `{hB3 1 0, hX3 1 0}`, flow-direction 2-cells `{hX3 0 0, hB2 1 0}`, global boundary = `I₂` (`inc (hB3 1 0) (hX3 0 0) = 1`, `inc (hX3 1 0) (hB2 1 0) = 1`, all other entries `0`). Satisfies `initialEmpty`, `B_block = 0`, `X_block`, `inc_parity`, `acyclic`, `tail_surj`, `tail_ker`, `support`, and `pairs` simultaneously!

### 6.3 Smallest Instance Exercising BOTH a Non-Trivial Handle Slide (H3c) AND an Active X Tower (H3d)
Add **1 honest 2-handle** at `X₁` (`X₁ = (two: 1, three: 2)`), keeping `B₁ = (1, 1)` and `X₀ = (0, 1)` (total **6 handles**):
- Augmented matrix at `M¹_1` is `[[1, 1], [0, 1]]` (`det = 1`), forcing 1 genuine `ElemOp.unitSlide` in H3c (`D¹_0 ↦ D¹_0 - D¹_1`);
- With 2 opposite-sign excess hits on one passed column in `M²_1`, `(XT 1).count = 1`, exercising H3d's post-pass X tower, `PostPassTowers.coverage`, and Row 11's `XDisk` simultaneously.
