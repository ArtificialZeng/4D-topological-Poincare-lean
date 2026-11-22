# H3_AUDIT.md — T1 Soundness Audit of Frozen H3 Statements (`H3aTargetR4`, `H3cTargetR4`, `H3dTargetR4`)

> Original theorem `poincare_4d_topological` is INCOMPLETE. All compiled evidence below lives in scope `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_h3_chain_r16_agy` (`H3XAuditT1.lean`, `H3XStatementsR5.lean`, `H3XNonVacuity.lean`).

## 1. Executive Verdict Table

| Frozen Statement | Actual Blueprint Input Inhabitance | Zero-Handles Case (`∀ i, X.three = 0`) | Universal Soundness Verdict | Status / Action |
|---|---|---|---|---|
| `H3aTargetR4` (`= H3aTargetR3 B Q.flowExport`) | **NONE** (`H2Read`, `FlowExportR3`, `JointExportR4` all OPEN; `JointExportR4 + CompareTargetR2` is **EMPTY** on any blueprint with handles via `H345.R2.joint_compare_has_no_handles`) | Open (still requires `5 ≤ B.raw.slabCount` & levels) | **FALSE** in `H3StatementR4` when `B.raw.slabCount < 5` (`h3aTargetR4_false_of_slabCount_lt_five`); **CONSISTENT** on `H2F.blueprintR2` (`slabCount = 6`), **UNDER-SPECIFIED** for H3c/H3d/H5/H6 | Repaired in `H3XStatementsR5.lean` (`CanonicalMiddleR5`) |
| `H3cTargetR4` (`= H3cTargetR3 B Q.flowExport`) | **NONE** (awaits H3a + H3b) | **PROVED TRUE** (`h3cTargetR4_of_zero_handles`) | **OVER-QUANTIFIED & SEAM-DEFECTIVE**: universal over arbitrary `(T, a)` whose `a.xsys.orient.ambient` has no smooth tie to `T.M2smooth`/`Xexport` and whose `K \ mainSection` is unconstrained outside `mainSection` (`no_sphere_crosses_wall_with_finite_hits`); **omits** `N.descending` avoidance of pushed B-tower collars and `π₁`-negligibility required by H3d | Repaired in `H3XStatementsR5.lean` (`CanonicalPassR5`) |
| `H3dTargetR4` (`= H3dTargetR3 B Q.flowExport`) | **NONE** (awaits H3a + H3b + H3c) | **PROVED TRUE** (`h3dTargetR4_of_zero_handles`) | **REFUTED / FALSE AS UNIVERSALLY QUANTIFIED**: 4 independent compiled obstructions on the literal frozen type (`h3d_empty_of_plus_root_hit`, `h3d_empty_of_minus_root_hit`, `h3d_empty_of_nonconstant_{N7,M1,M2}_height`, `h3d_empty_of_unjoined_Btower`, `h3d_empty_of_covered_M2_component`) | Repaired in `H3XStatementsR5.lean` (`CanonicalTowersR5`) |

## 2. Actual Input Inhabitance (Non-Vacuity Audit)

1. **`BlueprintR21 O`**: NO producer. `H2F.H2LeavesR2` has 20 open frame checks (`MASTER.md`, `MASTER_R2.md`).
2. **`FlowExportR3 B` / `JointExportR4 B` / `H345.R3.ExportDraft B`**: NO producer. H2 export leaves `MIDDLE`, `FLOW`, `SUPPORT`, `ORBITS`, `IDENT` are OPEN (`INIT` and `PAIRS` from `SUPPORT` are proved reductions).
   - **Master-frame COMPARE conflict**: Under `H345Leaves.lean` and `H345LeavesR2.lean`, `JointExportR4` + `CharacteristicCompareLeaf` (`CompareTargetR2`) forces `IsEmpty (H3.Handle B.core)` (`H345.R2.joint_compare_has_no_handles`, `H345.R2.jointActiveModel_empty`). Thus any active H3 package is impossible under `H345Certificate` / `H345CertificateR2`. The base scope's `H345LeavesR3.lean` / `H345JointR3.lean` has already dropped `COMPARE` and switched to `PackageR3` + `R3.ExportDraft`.
3. **`H3aTargetR4` inputs**: `(B, Q)` — **NONE** on the actual blueprint.
4. **`H3cTargetR4` inputs**: `(T : RawMiddle B.core, a : H3aCertificateR3 T, G0middleR3, AugmentedNonsingular T)` — **NONE** on the actual blueprint.
5. **`H3dTargetR4` inputs**: `(T, a, N, C, c, G0middleR3, G0pass)` — **NONE** on the actual blueprint.

## 3. Quantifier & Witness-Exposure Check

- **Can existential `H3aTargetR4` let `H3cTargetR4` / `H3dTargetR4` be proved for a different `T`?**
  **NO.** `H3cTargetR4` and `H3dTargetR4` quantify universally over `(T, a)` (and `(N, C, c)`), so `h3_assemblyR4` (`H3AssemblyR4.lean:98`) instantiates them on the exact `(T, a)` unpacked from `H3aTargetR4`.
- **Does `PackageR4` expose that `T` by name to H4/H5?**
  **YES**, at the `Type` level (`packageR4_exposes_same_T` in `H3XAuditT1.lean`): `p : PackageR4 B Q` exposes `p.toR3.T : RawMiddle B.core` (plus `a`, `N`, `C`, `c`, `X`, `J`, `d`) directly to `H4ReadR4`, `R2.H4Read`, `R2.H5Read`, `R11F.CanonicalReturns`, and `H345Certificate.anchored`. Only `H3TargetAtR4 := Nonempty (PackageR4 B Q)` erases `T` into `Prop`; `H345Certificate` / `H345CertificateR3` store `PackageR4` / `PackageR3` directly as data.

## 4. Detailed Findings & Compiled Refutations (`H3XAuditT1.lean`)

### 4.1 Degenerate Inputs Tested

1. **Zero handles (`∀ i, (B.raw.Xhandles i).three = 0`)**:
   - By `AugmentedNonsingular T`, `AIndex T i` is empty (`empty_AIndex_of_zero_three`), which forces `(B.raw.Xhandles i).two = 0`, `K.plus i = ∅`, `(B.raw.Bhandles i).two = 0`, and `(T.Bconstructed i).count = 0` (`empty_Bcount_of_zero_AIndex`).
   - Both **`H3cTargetR4`** (`h3cTargetR4_of_zero_handles`) and **`H3dTargetR4`** (`h3dTargetR4_of_zero_handles`, using `pi1Negligible_empty`) are **PROVED TRUE** unconditionally on zero handles.
2. **Blueprint with `B.raw.slabCount < 5`** (allowed by `Hypotheses B`):
   - `SlabLevelsR2` requires an injection `Fin 5 → Fin B.raw.slabCount`, which is impossible (`slabLevelsR2_empty_of_lt_five`).
   - **`H3aTargetR4` and `H3aTargetR3` are PROVABLY FALSE** (`h3aTargetR4_false_of_slabCount_lt_five`). Does not affect `H2F.blueprintR2` (`slabCount = 6`), only the universal `H3StatementR4`.
3. **Chunk with no B handles (`Bhandles = 0`) & column with two excess hits**:
   - In `H3dTargetR4`, ANY excess hit `e` in chunk `i` (e.g. a column with two opposite-sign excess hits) forces `(X.XT i).count ≥ 1` via `X.coverage i`, which forces `J.Xmorse i j : RelativeMorseData R (T.M2 i) (T.M2 i)` with `.flow = F.flow` (`X_flow`), forcing `F.flow.height` to be **constant on all of `T.M2 i`** (`h3d_empty_of_nonconstant_M2_height`).
   - `G0middleR3` and `G0pass` NEVER constrain `F.flow.height` on `T.M2 i` (nor on `T.N i 7`, `T.M1 i`).
4. **Arbitrary `(T, a, N, C, c)` with `G0middleR3` and `G0pass` (not coming from a coordinated construction)**:
   - **H3d-1 (`CollarOff` vs unconstrained `N.descending`)**: `H3dCertificateR3.plus_collar_off` / `minus_collar_off` evaluated at `s = 0` via `PushedCollar.collar_root` and `SheetAttachment.root_covers` require `N.descending i k` to miss EVERY point of the root circle of `T.Bthread i j` and `a.minus.thread i j`. Neither `PassNormalization`, `PostPassConfiguration`, `HandlePassCertificateR2`, nor `G0pass` imposes any disjointness between `N.descending` and `Bthread`/`minus.thread`. Compiled refutations: **`h3d_empty_of_plus_root_hit`**, **`h3d_empty_of_minus_root_hit`**. This is ALSO a fatal seam defect: `H3cTargetR4` can legally output `(N, C, c)` making `H3dCertificateR3` empty!
   - **H3d-2 (`RelativeMorseData` height constancy vs `B_flow`/`X_flow`)**: `J.Bmorse i j` + `B_flow` force `F.flow.height` constant on `T.N i 7` and `T.M1 i` whenever `(T.Bconstructed i).count > 0`; `J.Xmorse i j` + `X_flow` force `F.flow.height` constant on `T.M2 i` whenever any excess hit exists. Compiled refutations: **`h3d_empty_of_nonconstant_N7_height`**, **`h3d_empty_of_nonconstant_M1_height`**, **`h3d_empty_of_nonconstant_M2_height`**, plus concrete non-vacuous Euclidean model **`tilted_slice_no_constant_height`**.
   - **H3d-3 (Unattached / unframed `T.Bconstructed` in H3a)**: `H3aCertificateR3` + `G0middleR3` give `(T.Bconstructed i).tower j` only as a topological `TowerIn` and `BSystemR2.cover` only as an abstract bijection `Fin count × Bool ≃ SheetEvent d a` — no `ActualFramedTower`, no `CleanAttachment`, not even path-connectedness in `T.N i 7` between the root circle of `tower j` and the paired intersection of `cover.pair j`. Compiled refutation: **`h3d_empty_of_unjoined_Btower`**.
   - **H3d-4 (`H3dCertificateR2.negligible` vs unconstrained `N.descending`)**: `G0pass` does not certify `Pi1Negligible (T.M2 i) (N.descending ∪ A)`. Compiled refutation: **`h3d_empty_of_covered_M2_component`**.
   - **H3c wall & ambient under-specification**: `KIsSurgery` leaves `K⁺ \ mainPlus` unconstrained in `(B.raw.Xhandles i).middle`, and `A_negligible` is stated in `T.M1 i` rather than `(B.raw.Xhandles i).middle`; a 3-disk `D³` separating `(Xhandles i).middle` into `U₊ ⊔ U₋` can remain `π₁`-negligible in `T.M1 i` while blocking any `N.descending : Sphere2 → middle` with finite hits from crossing (`no_sphere_crosses_wall_with_finite_hits`). Furthermore, `a.xsys.orient.ambient` has no smooth compatibility with `T.M2smooth` or `B.Xexport`.
   - **H3a→H5/H6 under-specification**: `BSystemR2.casson` only constrains `T.N i 1`, omitting `H345.R2.CassonExtensionLeaf` on `T.N i 7 \ T.N i 1` and `∂N7 \ ∂N1`.

## 5. Minimal Repair (`H3XStatementsR5.lean`) and Master-Frame Diff

`H3XStatementsR5.lean` freezes the minimal canonical-witness R5 contract:
1. **`CanonicalMiddleR5 B F`**: bundles `(T, a, G0middleR3)` with constant `F.flow.height` on `N i 7`, `M1 i`, `M2 i`; B-tower smooth frames, clean attachments, pushed collars & `minusRequest`; `origD` collar avoidance; and `casson_N7_shell` / `casson_N7_boundary` (automatically proving `H345.R2.CassonExtensionLeaf`!).
2. **`CanonicalPassR5 M`**: replaces universal `H3cTargetR4` on ONE named `M`, adding `pass_off_plus_collar`, `pass_off_minus_collar`, and `pass_negligible`.
3. **`CanonicalTowersR5 M Ps`**: replaces universal `H3dTargetR4` on ONE named `(M, Ps)`, containing only genuine post-pass X-tower data; `Bmorse`, `Xmorse`, `same_height`, `B_flow`, `X_flow`, and `CollarOff` are assembled automatically.
4. **Zero-friction adapters**: `packageR3_of_canonicalR5` and `packageR4_of_canonicalR5` construct the **EXACT** frozen `PackageR3 B F` and `PackageR4 B Q`, exposing `M.T` verbatim (`packageR3_of_canonicalR5_T`), while `H3XReduction.h3Target_of_named_leaves` projects `M.casson_N7_shell` / `M.casson_N7_boundary` directly into `H345.R2.CassonExtensionLeaf p`.
5. **Compiled non-vacuity & counter-instance exclusion (`H3XNonVacuity.lean`)**: proves zero-handle inhabitance of `CanonicalPassR5 M` (`h3cTargetR5_of_zero_handles`), `CanonicalTowersR5 M Ps` (`h3dTargetR5_of_zero_handles`), and `PackageR3` (`packageR3_of_zero_handles_R5`), and proves that R5 excludes every T1 refutation (`slabCount_ge_five_of_canonicalR5`, `r5_blocks_nonconstant_heights`, `r5_blocks_plus_root_hit`, `r5_blocks_minus_root_hit`, `r5_blocks_unjoined_Btower`, `r5_blocks_covered_M2_component`).

### Exact Master-Frame Lines Affected
- `lead_h7_first_seam_r16/source/H345Joint.lean` lines **93–99**: `H3PhaseLeaves` / `h3_of_phaseLeaves` use universal `H3aTargetR4`, `H3cTargetR4`, `H3dTargetR4` (replace with `CanonicalMiddleR5` + `CanonicalPassR5` + `CanonicalTowersR5` → `packageR4_of_canonicalR5`).
- `lead_h7_first_seam_r16/source/H345Leaves.lean` lines **66–69** & `H345LeavesR2.lean` lines **22–26**: `H345Certificate` / `H345CertificateR2` still bind `JointDraft` + `CharacteristicCompareLeaf` + `PackageR4` (already superseded by `H345LeavesR3.lean`!).
- `lead_h7_first_seam_r16/source/H345JointR3.lean` lines **60–64**: `h3_of_export` still takes universal `H3aTargetR3`, `H3cTargetR3`, `H3dTargetR3` — replace with `packageR3_of_canonicalR5` / `H3XReduction.h3Target_of_named_leaves` (and `H345LeavesR3.lean` lines **22–28**, `H345CertificateR3`, needs **NO change** at all, because `h3Target_of_named_leaves` produces `PackageR3` and `H345.R2.CassonExtensionLeaf` verbatim!).
