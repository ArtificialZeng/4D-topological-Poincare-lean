# REPORT — CL-ACTUAL-NATIVE-CLEARING-MILESTONE-REVIEW

- Contract: integration `99b99aecb`.
- Reviewer: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_native_clearing_milestone_review/`.
- ACK: `7df0bc424`. Date 2026-10-24.

**Disclosure.** This chain consumes upstream producers I authored:
- `af868319e` (block interior);
- `cf1c23d39` (`block_local`, `isCompact_chartImage`);
- `e95956e5f` (smooth-piece localization);
- `06f377a51` (support cover);
- `bce3e76d3` (image transport);
- through root's GP, also `110cc9b61`, `cd351e59a`, `ba6b9c38b`.

My independence covers ROOT's proof bodies and assembly ONLY. It does not cover the dependency tree, and this is not
human-expert acceptance.

## Verdict

| root commit | scope | verdict |
|---|---|---|
| `d08bf1215` / `6420b0630` | `actual_chart_target_core_clearing` | **PASS_WITH_SCOPE** |
| `87965154a` / `c4ad4290e` | `actual_native_finite_avoidance`: the complete single-band finite chart iteration | **PASS_WITH_SCOPE** |
| CX-ACTUAL-NATIVE-MULTIBAND-AVOIDANCE | proof | **PENDING**: only the freeze `09099456b` is committed; the proof sources are untracked at review time and NOT counted |

No defect was found. There is no major premise defect.

**Scope.** For ANY finite compact smooth original arc family and ANY open `U` containing its intersection with ONE
original native band, there is an actual all-time isotopy of the SAME original finite quotient with:
- joint forward and inverse continuity, `H0 = id`, and stationarity after 1;
- one compact support `K ⊆ U`;
- the whole physical boundary fixed;
- `H 1 (arcs)` disjoint from the WHOLE band.

This is the arc/annular-shadow general-position prerequisite of Freedman 1982 p389 (4.3), for ONE band and GIVEN arcs.
The native changed-`C_j` arcs are not supplied, since they need the 4.2 reembedding. Nothing is claimed about Whitney
2+2, six-stage, infinite Casson or DET.

## Evidence re-checked (no rebuild)

- **Receipts.** All 10 final receipts were re-hashed:
  - TargetCore Target/Raw/Main/Audit;
  - NativeFiniteAvoidance Target/Raw/FiniteClearingInduction/NativeCoreStep/Main/Audit.
  - For each: the source sha256 equals the blob at the proof commit and the live file; the olean sha256 equals the live
    olean; exit 0; 0 `warning:`; 0 `sorry`.
- **Frozen sources.** Target/Raw are byte-identical between the freezes (`dd0f486f1`, `23c96a3a1`) and the proofs.
- **Audits.**
  - TargetCore: ALL4 (private 0, generated 0), closure 86,283.
  - NativeFiniteAvoidance: ALL12 (private 0, generated 0), closure 86,308. The owned declarations are listed in the
    audit log.
  - Both: std3 only, safety and exactRaw.
- **Sealed suppliers.** Root's avoidance LEAN_PATH resolves my `TerminalRayBlockInterior`,
  `AnnulusOneChartLocalization`, `SmoothPieceLocalization`, `AnnulusIntersectionSupportCover` and
  `FiniteSmoothImageTransport` to MY scopes. Each olean equals my receipt's `olean_sha256`.
- **Probe R1** (no receipt; `build/probes/runs/001-R1`; root env verbatim): exit 0, 0 warnings, std3.
  - `ActualFiniteChartRelativeAvoidance.blockTopology sign = inferInstance` by `rfl`.
  - `clears_with_univ`: the REAL producer at `U = univ` clears ANY arc family off the whole band, using only the arc
    data.

## Checklist (source lines at the proof commits)

`TC` = `TargetCoreMain.lean` / `TargetCoreTarget.lean`; `FCI` = `FiniteClearingInduction.lean`;
`NCS` = `NativeCoreStep.lean`; `NM` = `NativeFiniteAvoidanceMain.lean`; `NT` = `NativeFiniteAvoidanceTarget.lean`.

| # | question | evidence | verdict |
|---|---|---|---|
| 1 | Exact ORIGINAL quotient, nativeBand and charts | `FiniteKinkPlumbing.Space sign`; canonical `ChartIndex/sourceSet/chartMap`; root `b8153fb6f` `nativeBand` = literal `homotopyFun (symm (convexComb r s v), coreCircle k u)` (`NT:16-37`, `TC Target:18-50`). The topology is the canonical one (R1). | PASS |
| 2 | Quantifier order | `∀ n sign k r s ι c D f U, hyps → ∃ H K, …` (`NT:17-27`). `H` is chosen after all data. | PASS |
| 3 | Nonvacuity, allowed inputs | The only inputs are compact `D j`, C∞ `f j`, sources, open `U`, and `arcs ∩ band ⊆ U` (`NT:22-25`). There is no cover, move or GP output input. R1 instantiates `U = univ`. | PASS |
| 4 | Compact localization of ALL current arcs; inverse margin excludes incoming points | `TC Main:25-27`: my `e95956e5f` localizes ALL arcs to `closedBall z b`. `:37-43`: ONE GP call with `ε' = min ε (b-a)`. `:47-50`: displacement `< b-a`. `:53-77`: if `y = H 1 x` lies in the band core `closedBall z a`, then `p := h₁⁻¹ q` has `chartMap p = x` (`:58-61`, via the inverse mark) and `dist(p,z) < (b-a) + a = b` (`:62-68`). So `x` lies in the LOCALIZED arc region (`:69-71`), where the avoidance applies (`:77`). Every incoming point is covered. | PASS |
| 5 | Exact image equality | `:70` uses `hgimage` (e95956e5f clause 6: union = arcs ∩ chart b-ball image); `:73` uses `hBimage` (cf1c23d39 clause 4: union = band ∩ chart a-ball image). Both are equalities, not containments. | PASS |
| 6 | `CurveImage` = only finite smooth data | `NCS:16-20`: `∃` finite `ι`, charts, compact `D`, C∞ `f`, sources, `A` = literal union. There is no avoidance or move field. It is maintained by `curveImage_transport` (`:29-41`, via my `bce3e76d3` and root's `SmoothChartTransport`). | PASS |
| 7 | `finite_clearing` and `step` discharge all generic success inputs | `FCI:54-89` is a generic induction whose only hypothesis is `step`. `NM:45-51` supplies `step` for EVERY `j, A', T'` from `native_core_step` (`NCS:44-76`), which is proved from root's target core (`:65-69`). There is no residual success premise. | PASS |
| 8 | Protection of residual `B \ initial OPEN cores` plus prior CLOSED cores | `NM:26-44`: `O` = union of open inner chart balls; `T = B \ O` is compact, and `A ∩ T = ∅` by the cover. `C j` = band ∩ CLOSED `ρ₁`-ball image, compact. `FCI:75-76`: after step `j` the protected set becomes `T ∪ C j`. `NCS:60-76`: protection is via root's compact-pair protection with `P = A ×ˢ T` (pairs distinct since `A ∩ T = ∅`), so `H 1 '' A ∩ T = ∅`. | PASS |
| 9 | Composition: all-time continuity, inverse, support, boundary | `FCI:24-50`, `controlled_trans`: both joint continuities, `H0`, stationarity, support `K ∪ L ⊆ U` compact, and the boundary fixed. Final closure clause at `NM:65-69` (`closure_minimal`). | PASS |
| 10 | Final `B` covered | `NM:55-62`: `x ∈ B` is either in `O`, hence in some `C j` (open ball ⊆ closed ball), or in `T`. Both are cleared. | PASS |
| 11 | Empty finite index cases | `ι` empty gives `A = ∅`. `m = 0` gives `O = ∅` and `T = B`. Empty `Finset.univ` uses the base case `controlled_refl` (`FCI:65-71`). | PASS |
| 12 | No alternate topology | `blockTopology := inferInstance`, defeq to canonical (R1, `rfl`). | PASS |
| 13 | No unproved axiom or unsafe | Audits ALL4 / ALL12 std3, safety, exactRaw. Receipts verified. | PASS |
| 14 | My withdrawn per-ball overclaim (`b3f9f9257`) is NOT used | Root uses the UNION `O` plus the residual `T`, never per-ball containment (`NM:26-44`). | PASS |

## Observations (non-blocking)

- **O1.** The single-band final target (`NT`) does not export `CurveImage sign (H 1 '' A)`, although `finite_clearing`
  produces it (`hQnew`, `NM:52`, discarded). It also does not export the composed `H`'s `SmoothChartTransport`, chart
  marks or arbitrary compact-relation protection. The frozen multiband target `09099456b` ADDS the `CurveImage` output,
  which is good. If later steps must preserve other already-separated data (2-disk points/arcs, other bands), an
  arbitrary compact `P`-protection output should also be exported.
- **O2.** The composition is pointwise in time, `t ↦ (L t).trans (G t)`, rather than a sequential concatenation. It is
  a valid isotopy from `id` to `G 1 ∘ L 1` with all the stated controls, and the target only constrains endpoints and
  all-time controls.
- **O3.** `native_core_step` uses `ε = 1`. No smallness is exported, and none is claimed.

## Multiband delta

Only the frozen `NativeMultibandAvoidanceTarget` (`09099456b`) is committed. It is the same statement with
`B = ⋃ l, range nativeBand_l` and an added `CurveImage` output. It is consistent with my `06f540abb` finite-band
producer, which its import uses. The proof is uncommitted, so it is **PENDING** and not reviewed as accepted.

## Not claimed

- the multiband proof;
- native changed-`C_j` arcs (4.2);
- Whitney 2+2, six-stage, infinite Casson, DET;
- the original theorem, which is OPEN. I give no completion percentage.
