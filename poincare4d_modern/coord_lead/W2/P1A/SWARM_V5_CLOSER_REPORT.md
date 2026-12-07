# AGY #59 — Frontier #2 `v5_canon` Rewiring & Audit Report (`W2` Complete & Gated; `W3` Honestly Blocked on 1 Field)

**Agent**: AGY #59 (`gemini-4-neon-xhigh`)
**Work Order**: `coord_lead/W2/CLAUDE_LEAD_MSG_02.md` §1b, §1c (W2 & W3)
**Date (UTC)**: 2026-12-06 (20:17Z)

---

## Executive Summary & Honest Residual Count

| Workstream | Status | Open DET Residuals | Notes |
| :--- | :--- | :---: | :--- |
| **W2** (`v5_canon` interface, frozen `hP1A_v3` reduction, W4 base-family stack, turnkey Frontier #2 seal) | **COMPLETE & KERNEL-GATED** | — | 2 new Lean modules (`1,081 L` + `1,633 L`), **0 `sorry`**, **0 warnings**, **8/8 `gate_file.sh` roots passed** (`exit=0`, axioms strictly `[propext, Classical.choice, Quot.sound]`). |
| **W3** (`Accept/Swarm_P1A_Stage4_V5.lean` + `Final/Frontier_Swarm_V5.lean`) | **HONESTLY BLOCKED (1 field)** | **4 (NOT 3)** | `final_cap_whitney_clear` has **11 projections across 8 active Frontier #3 `SwarmTorus*` files** and is **NOT** proved by `#41 v3`'s `SwarmW12PreparedStage3Output_v5`. Per Claude Lead's strict W2 selection rule, it is **RETAINED**. Neither `Accept/Swarm_P1A_Stage4_V5.lean` nor `Final/Frontier_Swarm_V5.lean` was created. |

> **Bottom Line**: Open DET residual count remains **4** (`P1AWhitneyCompletionHyp_v4_canon` / `P1AWhitneyCompletionHyp_v5_canon`, `P1AStage4TorusAttachments_v4_canon` / `v5_canon`, `P1BHeight2CoreCapSeparationV3_v2`, `P1BSeparatedGeometricTowerAssemblyV3_v2`). By compilation (`swarmV5_canon_of_w12_and_finalCapWhitneyClear`), **`final_cap_whitney_clear`** is proved to be the **single, exact, only** field separating `#41 v3`'s unconditional `SwarmW12PreparedStage3Output_v5` from `P1AWhitneyCompletionHyp_v5_canon`.

---

## 1. Deliverables & SHA-256 Inventory

### Created Modules (W2)

| File | Lines | SHA-256 | Build Status |
| :--- | :---: | :--- | :--- |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Interface4D.lean` | 1,081 | `850e50584bca3aff8bdf556f24d1d1a17a03b41bce488011cd610707d37de062` | `lake build` exit 0, 0 warnings |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean` | 1,633 | `dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde` | `lake build` exit 0, 0 warnings |

### Intentionally Absent Modules (W3 — Blocked Pending `final_cap_whitney_clear`)

- `Poincare4DModern/Accept/Swarm_P1A_Stage4_V5.lean` — **NOT created** (no unconditional proof of `P1AWhitneyCompletionHyp_v5_canon` exists yet without discharging `final_cap_whitney_clear` via BKKPR Prop. 16.1 pp. 231–232).
- `Poincare4DModern/Final/Frontier_Swarm_V5.lean` — **NOT created** (preserves the `Frontier_Swarm_V5.lean` slot for an honest 3-residual closure once `Accept/Swarm_P1A_Stage4_V5.lean` is unconditionally inhabited).

### Key Exported Declarations

From `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Interface4D.lean`:
- `Poincare4DModern.Core.P1APreparedStage3Output_piece_v5` (65 fields = 81 − 16)
- `Poincare4DModern.Core.P1APreparedStage3Output_v5`
- `Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5`
- `Poincare4DModern.Core.P1APreparedStage3Output_piece.toV5`, `P1APreparedStage3Output_v4.toV5`, `SwarmCliffordModelLiftEq.toV5`
- `Poincare4DModern.Core.P1APreparedStage3Output_piece_v5.toOG`, `toOG_twoRound`
- Complete `_piece_v5` Stage 4 preparation stack: `P1APunctureChoice_piece_v5`, `choosePunctures`, `P1ABaseFamily_piece_v5`, `P1ATorusChartPieces_piece_v5`, `P1ASeparatedBaseFamilies_piece_v5`, `exists_final_inwardMatch`, `protected_band_subset_collar`

From `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean`:
- `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon : Prop`
- `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon : Prop`
- `Poincare4DModern.Core.stage4_v3_of_v5_torus_canon`
- `Poincare4DModern.Core.p1a_reduction_v3_of_v5_canon : P1AWhitneyCompletionHyp_v5_canon → P1AStage4TorusAttachments_v5_canon → hP1A_v3` (**verbatim untouched frozen `hP1A_v3`**)
- `Poincare4DModern.Core.p1aWhitneyCompletionHyp_v5_canon_of_v4_canon : P1AWhitneyCompletionHyp_v4_canon → P1AWhitneyCompletionHyp_v5_canon`
- W4-ready base-family stack: `exists_thinned_base`, `exists_collar_safe_thinning_at_v3`, `exists_disjoint_free_thinned_bases`, `baseFamilyBoundedAt_v3`, `exists_disjoint_base_families_v3`, `nonempty_separatedBaseFamilies`, `swarmV5_badCentral`
- Turnkey 1-cap-contraction-free Frontier #2 seal: `SwarmV5TubedCapsPackage`, `swarmV5_assemble_v5_canon`, `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`
- Compiled 1-field diagnostic bridge from `#41 v3`: `swarmV5_canon_of_w12_and_finalCapWhitneyClear`

---

## 2. Complete 81-Field Projection & Retention Audit (`P1APreparedStage3Output_piece`)

Claude Lead's W2 selection rule (`coord_lead/W2/CLAUDE_LEAD_MSG_02.md` §1c W2):
> *Remove ONLY obstructed fields projected **0 times** by the Stage 4 bridge AND **0 times** by all `SwarmTorus*` files; verify by compilation, not by reading.*

### 2.1 Removed Fields (16 of 81 — All Asymmetric 1-Cap / 2-Copy Contraction Fields)

Every field below is part of the obstructed asymmetric 1-cap/2-copy half-contraction mechanism and has **0 projections** across the Stage 4 bridge (`Stage4Piece*`, `SwarmTorusV4Interface4D`, `SwarmTorusV4Canon4D`) and **0 projections** across all active Frontier #3 `SwarmTorus*` files (only `contraction_neck_in_body` appeared once as a struct-update copy in the standalone reparametrization audit `SwarmTorusInterfaceAudit4D.lean:75`). All 16 are also listed one-by-one in the header docstrings of both new Lean files.

| # | Removed Field Name | Bridge Projections | Active `SwarmTorus*` Projections | Reason |
| :-: | :--- | :-: | :-: | :--- |
| 1 | `contraction` | 0 | 0 | Asymmetric 1-cap/2-copy contraction family |
| 2 | `contraction_cap_index` | 0 | 0 | Asymmetric 1-cap/2-copy contraction metadata |
| 3 | `contraction_offset` | 0 | 0 | Asymmetric 1-cap/2-copy contraction offset |
| 4 | `contraction_offset_distinct` | 0 | 0 | Asymmetric 1-cap/2-copy contraction offset distinctness |
| 5 | `contraction_cap_param` | 0 | 0 | Asymmetric 1-cap/2-copy contraction parameterization |
| 6 | `contraction_param_embedding` | 0 | 0 | Asymmetric 1-cap/2-copy contraction embedding |
| 7 | `contraction_param_disjoint` | 0 | 0 | Asymmetric 1-cap/2-copy contraction disjointness |
| 8 | `contraction_cap_agrees` | 0 | 0 | Asymmetric 1-cap/2-copy contraction cap agreement |
| 9 | `contraction_neck` | 0 | 0 | Asymmetric 1-cap/2-copy contraction neck |
| 10 | `contraction_neck_annulus` | 0 | 0 | Asymmetric 1-cap/2-copy contraction neck annulus |
| 11 | `contraction_param_cover` | 0 | 0 | Asymmetric 1-cap/2-copy contraction cover |
| 12 | `contraction_neck_in_body` | 0 | 0* | Asymmetric 1-cap/2-copy neck-in-body (*1 audit copy in `SwarmTorusInterfaceAudit4D.lean:75`) |
| 13 | `contraction_clear` | 0 | 0 | Asymmetric 1-cap/2-copy clearance |
| 14 | `contraction_small` | 0 | 0 | Asymmetric 1-cap/2-copy diameter bound |
| 15 | `contraction_unique_hit` | 0 | 0 | Asymmetric 1-cap/2-copy unique hit |
| 16 | `final_tubing` | 0 | 0 | Asymmetric 1-cap/2-copy final tubing witness |

### 2.2 Retained Fields (65 of 81)

- **64 fields** (plus all 6 clauses of `P1APreparedStage3Output_v4` and `SwarmCliffordModelLiftEq_v5`): unconditionally supplied by `#41 v3`'s `SwarmW12PreparedStage3Output_v5` (`B` + `U` in `SwarmWhitney12_ThinFToSeal_CapsAndClause64D.lean` + `Final4D.lean`), verified by compilation in `swarmV5_canon_of_w12_and_finalCapWhitneyClear`.
- **1 critical retained field: `final_cap_whitney_clear` (Field #73)** — **NOT** dropped because:

#### (a) Hard Projection Count in Active Frontier #3 `SwarmTorus*` Files (11 sites / 8 files)

| # | Active `SwarmTorus*` File | Line(s) | Scope Required | Claude-Gated? |
| :-: | :--- | :---: | :--- | :---: |
| 1 | `BKKPR15_16Stage4_SwarmTorusDirectV4_Stage1Assembly.lean` | L371 | Full `final_cap_whitney_clear` | — |
| 2 | `BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean` | L624 | Full `final_cap_whitney_clear` | Imported by gated `04A` (`57941`) & `04B` (`57984`) |
| 3 | `BKKPR15_16Stage4_SwarmTorusParallelLift4D.lean` | L664, L670 | Full `final_cap_whitney_clear` | — |
| 4 | `BKKPR15_16Stage4_SwarmTorusPreparation4D.lean` | L145 | Full `final_cap_whitney_clear` | — |
| 5 | `BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer.lean` | L94 | Full `final_cap_whitney_clear` | — |
| 6 | `BKKPR15_16Stage4_SwarmTorusStage1Necks4D.lean` | L1338, L1540 | Full `final_cap_whitney_clear` | Yes (`54432`) |
| 7 | `BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean` | L396, L758 | L396 outer half-collar only; **L758 full** | Yes (`57654`) |
| 8 | `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean` | L532 | Outer half-collar only | — |

Only 2 of the 11 sites (`TwoRoundS2_03:532` and `Stage2Integration4D:396`) could be satisfied by `U`'s weaker outer-half-collar clearance; the remaining **9 sites across 7 files genuinely consume full `final_cap_whitney_clear`** (`Disjoint (Set.range (meridian_tubed k b).framing) (⋃ l, Set.range (S.whitney l).core)`).

#### (b) Why `#41 v3`'s `SwarmW12` Cannot Prove `final_cap_whitney_clear`

`SwarmW12UncondMeridianTubing` (`CapsAndClause64D.lean`) constructs `meridianA_tubed` / `meridianB_tubed` by tubing the meridian discs into parallel pushoffs `gA`/`gB` of the **original** `A.G` dual spheres while keeping the **original** Whitney discs `S.whitney l` fixed. Since `A.G` intersects `S.whitney l` generically, `SwarmW12` only has `pipe_and_raw_whitney_clear` (outside `range gA/gB`), NOT full `final_cap_whitney_clear`.

#### (c) Why `final_cap_whitney_clear` Is Mathematically Essential (BKKPR Prop. 16.1–16.2, pp. 228–233)

In BKKPR Proposition 16.1 (pp. 228–232), avoiding the Whitney discs `{W_l}` with the caps of `{Σ^c_k}` is achieved **without** 1-cap contraction by:
1. Forming the **symmetric** contraction `S_k` of each capped surface `Σ^c_k` (using BOTH caps `A` and `B` symmetrically, creating only double points among `{S_k}` and keeping `S_k` disjoint from `F'`).
2. Pushing the dual spheres `{D'_l}` off `{S_k}` along the ribbon / contraction tracks to produce new Whitney discs `{W_l}` disjoint from `{S_k}`.
3. Tubing the caps of `{Σ^c_k}` into `{S_l}` (which are disjoint from the new `{W_l}`), yielding genuine `final_cap_whitney_clear`.

BKKPR Proposition 16.2 (p. 233) explicitly takes "the caps of `{Σ^c_k}` miss `{W_k}`" as an input so that attaching Stage 1 / Stage 2 bodies along `{W_k}` keeps caps off foreign Whitney cores. Dropping `final_cap_whitney_clear` while keeping `W_k` fixed would violate Claude Lead's W2 selection rule, break 8 active Frontier #3 files in W4, and shift an obstructed geometry obligation into `P1AStage4TorusAttachments_v5_canon`.

---

## 3. Verbatim Rooted Kernel Gate Outputs (`coord_lead/tools/gate_file.sh`)

All 8 roots were independently gated via `GATE_SCRATCH=/tmp/gate_v5_canon bash coord_lead/tools/gate_file.sh <file> <root> .lake/build/lib/lean`. Every gate returned `exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, and axioms strictly subset of `[propext, Classical.choice, Quot.sound]`.

### 3.1 `SwarmTorusV5Interface4D.lean` — `P1APreparedStage3Output_piece_v5.toOG_twoRound`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Interface4D.lean 20:15:41Z sha256=850e50584bca3aff8bdf556f24d1d1a17a03b41bce488011cd610707d37de062
WALK root=Poincare4DModern.Core.P1APreparedStage3Output_piece_v5.toOG_twoRound visited=51179
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.P1APreparedStage3Output_piece_v5.toOG_twoRound : {M : Type} →
  [inst : MetricSpace M] →
    [inst_1 : SecondCountableTopology M] →
      [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M] →
        [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M] →
          {r : M → Poincare4DModern.Core.HalfLine} →
            {K : Set M} →
              {ι : Type} →
                {η_fill : Poincare4DModern.Core.ControlRadius} →
                  {P :
                      Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r
                        (Poincare4DModern.Core.p1aPieceInputRadius (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill))
                        K ι} →
                    Poincare4DModern.Core.P1APreparedStage3Output_piece_v5
                        (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill) P →
                      Poincare4DModern.Core.TwoScaleProp16_1Output P
                        (Poincare4DModern.Core.p1aRebasedOuterRadius η_fill) η_fill
exit=0 20:15:54Z
```

### 3.2 `SwarmTorusV5Canon4D.lean` — `p1a_reduction_v3_of_v5_canon` (Primary W2 Root)

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean 20:15:41Z sha256=dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde
WALK root=Poincare4DModern.Core.p1a_reduction_v3_of_v5_canon visited=57222
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.p1a_reduction_v3_of_v5_canon : Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon →
  Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon → Poincare4DModern.Core.hP1A_v3
exit=0 20:16:22Z
```

### 3.3 `SwarmTorusV5Canon4D.lean` — `stage4_v3_of_v5_torus_canon`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean 20:15:41Z sha256=dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde
WALK root=Poincare4DModern.Core.stage4_v3_of_v5_torus_canon visited=53250
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 20:16:21Z
```

### 3.4 `SwarmTorusV5Canon4D.lean` — `p1aWhitneyCompletionHyp_v5_canon_of_v4_canon`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean 20:16:35Z sha256=dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde
WALK root=Poincare4DModern.Core.p1aWhitneyCompletionHyp_v5_canon_of_v4_canon visited=49119
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.p1aWhitneyCompletionHyp_v5_canon_of_v4_canon : Poincare4DModern.Core.P1AWhitneyCompletionHyp_v4_canon →
  Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon
exit=0 20:17:19Z
```

### 3.5 `SwarmTorusV5Canon4D.lean` — `P1APreparedStage3Output_piece_v5.nonempty_separatedBaseFamilies`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean 20:16:35Z sha256=dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde
WALK root=Poincare4DModern.Core.P1APreparedStage3Output_piece_v5.nonempty_separatedBaseFamilies visited=47763
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 20:17:19Z
```

### 3.6 `SwarmTorusV5Canon4D.lean` — `swarmV5_assemble_v5_canon`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean 20:16:35Z sha256=dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde
WALK root=Poincare4DModern.Core.swarmV5_assemble_v5_canon visited=49740
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 20:17:20Z
```

### 3.7 `SwarmTorusV5Canon4D.lean` — `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean 20:16:35Z sha256=dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde
WALK root=Poincare4DModern.Core.swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps visited=49746
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 20:17:20Z
```

### 3.8 `SwarmTorusV5Canon4D.lean` — `swarmV5_canon_of_w12_and_finalCapWhitneyClear` (Compiled 1-Field Diagnostic)

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean 20:15:41Z sha256=dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde
WALK root=Poincare4DModern.Core.swarmV5_canon_of_w12_and_finalCapWhitneyClear visited=52316
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmV5_canon_of_w12_and_finalCapWhitneyClear : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η_fill : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι}
  {A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))}
  (Q5 : Poincare4DModern.Core.SwarmW12PreparedStage3Output_v5 η_fill P A),
  (∀ (k : Q5.B.S3.S.κ),
      Disjoint (Set.range ⇑(Q5.U.meridianA_tubed k).framing) (⋃ l, Set.range ⇑(Q5.B.S3.S.whitney l).core)) →
    (∀ (k : Q5.B.S3.S.κ),
        Disjoint (Set.range ⇑(Q5.U.meridianB_tubed k).framing) (⋃ l, Set.range ⇑(Q5.B.S3.S.whitney l).core)) →
      ∃ Qv,
        (∀ (i : ι), (Qv.Q.S.F' i).core = (A.F i).core) ∧
          (∀ (i : ι), (Qv.Q.S.G' i).core = (A.G i).core) ∧
            Nonempty (Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv)
exit=0 20:16:22Z
```

---

## 4. Hygiene & Write-Domain Audit

- `git diff --name-only`: **empty** (zero tracked or frozen files modified; `Frontier_Swarm_V4.lean`, `SwarmTorusV4*`, `SwarmWhitney12_*`, `CLAUDE_GATE_REQUESTS.md`, `sources/`, and all 29 frozen files untouched).
- Regex scan `\b(sorry|admit|axiom)\b` on `*SwarmTorusV5*.lean`: **0 matches**.
- Regex scan `^\s*instance\b` on `*SwarmTorusV5*.lean`: **0 matches** (zero anonymous instances).
- Compiler warnings on both new modules: **0 warnings**.
- Only single-target `lake build` commands executed (no `lake clean`, no global `lake build`).

---

## 5. Next Handoffs (Unblocking `4 → 3` & Parallel W4)

1. **For Claude Lead (W2 Gate Request — NOT written to `CLAUDE_GATE_REQUESTS.md` directly due to exclusive write-domain boundary)**:
   Ready-to-append entry:
   ```text
   - 2026-12-06 20:17Z | AGY #59 | W2 `v5_canon` bridge | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusV5Canon4D.lean` (`dad511a4d30d1489169192fe4e7e2f9044005a5e795de25ed53ce0259fa36bde`, deps `SwarmTorusV5Interface4D.lean` `850e50584bca3aff8bdf556f24d1d1a17a03b41bce488011cd610707d37de062`) | roots: `Poincare4DModern.Core.p1a_reduction_v3_of_v5_canon` (57222), `Poincare4DModern.Core.swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps` (49746), `Poincare4DModern.Core.swarmV5_canon_of_w12_and_finalCapWhitneyClear` (52316) | 16 contraction fields removed, `final_cap_whitney_clear` retained (11 projections across 8 `SwarmTorus*` files); W3 honestly held pending `final_cap_whitney_clear` (`#48`).
   ```
2. **For `#48` (`SwarmWhitney13_04HToFinalSeal_Part1A..1D`) — Fast Path to `4 → 3`**:
   Once BKKPR Prop. 16.1 pp. 231–232 (symmetric contraction `S_k` + ribbon push-off of `{D'_l}` to new `{W_l}` + tubing caps into `{S_l}`) produces a `SwarmV5TubedCapsPackage S3` for every `(P, A)`, plugging it directly into `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps` proves `P1AWhitneyCompletionHyp_v5_canon` in ~5 lines, immediately unblocking `Accept/Swarm_P1A_Stage4_V5.lean` and `Final/Frontier_Swarm_V5.lean` (`4 → 3`).
3. **For W4 (Frontier #3 `SwarmTorus*` → `v5_canon`)**:
   All `_piece_v5` Stage 4 preparation structures, `P1ASeparatedBaseFamilies_piece_v5`, `nonempty_separatedBaseFamilies`, `baseFamilyBoundedAt_v3`, and `final_cap_whitney_clear` are already present and gated in `SwarmTorusV5Interface4D` + `SwarmTorusV5Canon4D`. W4 can proceed mechanically in parallel with `#48`.
