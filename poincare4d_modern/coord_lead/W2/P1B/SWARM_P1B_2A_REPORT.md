# Pillar 1B Direct V2 — Step 2A Closure Report (`AGY_P1B_2A`)

**Timestamp:** `2026-12-07T03:52Z` (`11:52 GMT+8`, 33 minutes ahead of the `04:25Z` scan cutoff)  
**Lane:** `p1b-2A` (`AGY_P1B_2A`)  
**Unique Named Target:** `Poincare4DModern.Core.P1BDirectV2Step2Sub1_SixLevelBody (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)`  
**Status:** **UNCONDITIONALLY CLOSED (`1/6` Pillar B named sublemmas closed!) + Enriched `Rim` / `T6_dual_L_clear` / `T6_dual_stage1_slice` exported for `p1b-2B`!**

---

## 1. Deliverables & Exclusive Write-Domain Verification

- **Source file:** [OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean)
- **Compiled overlay `.olean`:** [OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.olean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.olean)
- **Report:** [SWARM_P1B_2A_REPORT.md](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/coord_lead/W2/P1B/SWARM_P1B_2A_REPORT.md)
- **Post-build SHA-256 (`shasum -a 256`):**
  ```
  822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d  Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean
  ```
- **Build & timestamp hygiene:**
  - Direct build exited `0` (`BUILD_OK`, 0 warnings, 0 errors).
  - `.lean` mtime: `2026-12-07T11:51:17+0800` < `.olean` mtime: `2026-12-07T11:51:20+0800`.
  - Forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `sorryAx`): **`0`**.
  - Zero edits outside exclusive write domain (`Step2A_SixBody_*` + `SWARM_P1B_2A_REPORT.md`).

---

## 2. Exported Theorems & Summary Table (9/9 Local Gate PASS)

| Theorem | Kind | `visited` | Axioms | Purpose |
| :--- | :--- | --: | :--- | :--- |
| **`Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_uncond`** | **UNCONDITIONAL CLOSURE (`1/6`)** | `70,526` | `[propext, Quot.sound, Classical.choice]` | Closes `P1BDirectV2Step2Sub1_SixLevelBody (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)` directly from arbitrary `H5` via `p1bStep2_exists_rerootedSixLevelRim` |
| **`Poincare4DModern.Core.swarm_p1b_2A_exists_enriched_sixLevelBody_uncond`** | **UNCONDITIONAL EXPORT (`p1b-2B`)** | `70,522` | `[propext, Quot.sound, Classical.choice]` | Unconditionally builds `P1BDirectSixLevelBodyEnriched D H5` carrying `body`, `rim` (`P1BDirectRerootedSixLevelRim`), `T6_eq`, `T6_dual_L_clear`, `T6_dual_stage1_slice`, and `T6_stage1_patch_core_iff` |
| `Poincare4DModern.Core.swarm_p1b_2A_extra_dual_L_clear` | UNCONDITIONAL HELPER | `52,286` | `[propext, Quot.sound, Classical.choice]` | Proves `Disjoint (range (D.Q.dual k).framing) (E.T6.Φ '' E.T6.L)` on any `E : P1BDirectRerootedSixLevelExtra D H5 k` |
| `Poincare4DModern.Core.swarm_p1b_2A_extra_dual_stage1_slice` | UNCONDITIONAL HELPER | `52,278` | `[propext, Quot.sound, Classical.choice]` | Proves exact set equality `range (D.Q.dual k).framing ∩ (E.T6.Φ '' r₁.surface.image) = (fun v => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' univ` on any `E : P1BDirectRerootedSixLevelExtra D H5 k` |
| `Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_of_extra1` | UNCONDITIONAL CLOSURE (PARAMETRIC) | `70,527` | `[propext, Quot.sound, Classical.choice]` | Proves `P1BDirectV2Step2Sub1_SixLevelBody Extra1` for any `Extra1 : P1BDirectV2Extra1Pred` |
| `Poincare4DModern.Core.swarm_p1b_2A_step2_of_sub2` | REDUCTION | `70,547` | `[propext, Quot.sound, Classical.choice]` | Discharges Sublemma 2A unconditionally: `P1BDirectV2Step2Sub2_Level7BalancedCaps (fun ... => True) → P1BDirectV2Step2` |
| `Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_sub2` | REDUCTION | `70,545` | `[propext, Quot.sound, Classical.choice]` | Witness-chain form: `P1BDirectV2Step2Sub2_Level7BalancedCaps Extra1 → P1BDirectV2Step2ExtraHyp Extra1 (fun ... => True)` |
| `Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_enrichedCaps` | REDUCTION (FOR `p1b-2B` & ROUTE A) | `70,545` | `[propext, Quot.sound, Classical.choice]` | Consumes `P1BDirectV2Step2A_CapsFromEnrichedHyp` (given `P1BDirectSixLevelBodyEnriched D H5`) and exports `P1BDirectV2Step2A_EnrichedExtra2` (`T6_dual_L_clear ∧ T6_dual_stage1_slice ∧ stage1_patch_core_iff`) into `P1BDirectV2Step2ExtraHyp` |
| `Poincare4DModern.Core.swarm_p1b_2A_step2_of_enrichedCaps` | REDUCTION (FOR `p1b-2B`) | `70,547` | `[propext, Quot.sound, Classical.choice]` | Literal `P1BDirectV2Step2` directly from `P1BDirectV2Step2A_CapsFromEnrichedHyp` |

---

## 3. Handoff Guide for Downstream Lanes

- **For `p1b-2B` (`P1BDirectV2Step2Sub2_Level7BalancedCaps` / enriched Step-2 cap closure):**
  - Import `Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D`.
  - Consume `E6 : P1BDirectSixLevelBodyEnriched D H5` via `swarm_p1b_2A_exists_enriched_sixLevelBody_uncond ε P OG D H5`, or target `P1BDirectV2Step2A_CapsFromEnrichedHyp` directly and close `P1BDirectV2Step2` (or `P1BDirectV2Step2ExtraHyp ... P1BDirectV2Step2A_EnrichedExtra2`) via `swarm_p1b_2A_step2_of_enrichedCaps` / `swarm_p1b_2A_step2Extra_of_enrichedCaps`.
  - Every `E6 : P1BDirectSixLevelBodyEnriched D H5` carries `E6.body`, `E6.rim k : P1BDirectRerootedSixLevelRim D H5 k` (with `(E6.rim k).extra.T6 = E6.body.T6 k`), `E6.T6_dual_L_clear`, `E6.T6_dual_stage1_slice`, and `E6.T6_stage1_patch_core_iff` (avoiding `p1b-auditor` Finding W1 on bare `B6`).
- **For `integrator` (`Final/Frontier_Swarm_V6.lean`):**
  - `P1BDirectV2Step2Sub1_SixLevelBody (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)` can be immediately eliminated from the open assumptions using `Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_uncond` (reducing Pillar B's open named sublemmas from `6` to `5`, or wiring `swarm_p1b_2A_step2_of_sub2`).
- **Ready-to-append lines for `CLAUDE_GATE_REQUESTS.md` (for coordinator; not written by this lane):**
  ```text
  2026-12-07T11:52+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean | Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_uncond | 822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d | [MSG 10 §3 UNCONDITIONAL SUBLEMMA CLOSURE 1/6 — p1b-2A, .direct overlay, local visited=70526] Unconditionally closes P1BDirectV2Step2Sub1_SixLevelBody (fun ... => True) for arbitrary H5 via compiled p1bStep2_exists_rerootedSixLevelRim; 0 warnings, axioms=[propext, Quot.sound, Classical.choice], sorryAx=false, unknown=0, unsafe_or_partial=0; .lean 11:51:17 < .olean 11:51:20
  2026-12-07T11:52+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean | Poincare4DModern.Core.swarm_p1b_2A_exists_enriched_sixLevelBody_uncond | 822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d | [MSG 10 §3 UNCONDITIONAL ENRICHED EXPORT — p1b-2A -> p1b-2B, .direct overlay, local visited=70522] Unconditionally exports P1BDirectSixLevelBodyEnriched D H5 bundling body + P1BDirectRerootedSixLevelRim + T6_dual_L_clear + exact T6_dual_stage1_slice + T6_stage1_patch_core_iff for p1b-2B; 0 warnings, standard 3 axioms
  2026-12-07T11:52+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean | Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_enrichedCaps | 822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d | [MSG 10 §3 REDUCTION — p1b-2A, .direct overlay, local visited=70545] Discharges Step 2A and reduces witness-chain Step 2 (exporting P1BDirectV2Step2A_EnrichedExtra2: T6_dual_L_clear ∧ T6_dual_stage1_slice ∧ stage1_patch_core_iff) to P1BDirectV2Step2A_CapsFromEnrichedHyp; 0 warnings, standard 3 axioms
  ```

---

## 4. Verbatim Gate & Verification Logs

### 4.1 Post-Build Hash, Timestamps, and Forbidden-Token Scan

```text
$ shasum -a 256 Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean && stat -f '%Sm %N' -t '%Y-%m-%dT%H:%M:%S%z' Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.olean && (grep -En '\b(sorry|admit|axiom|unsafe|partial|implemented_by|extern|native_decide|sorryAx)\b' Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean || echo "FORBIDDEN_TOKENS=0")
822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d  Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean
2026-12-07T11:51:17+0800 Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean
2026-12-07T11:51:20+0800 Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.olean
FORBIDDEN_TOKENS=0
```

### 4.2 Verbatim `gate_file.sh` Outputs (9/9 PASS)

```text
$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_uncond Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:41Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_uncond visited=70526
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_uncond : Poincare4DModern.Core.P1BDirectV2Step2Sub1_SixLevelBody
  fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 => True
exit=0 03:51:49Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_exists_enriched_sixLevelBody_uncond Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:41Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_exists_enriched_sixLevelBody_uncond visited=70522
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_2A_exists_enriched_sixLevelBody_uncond : ∀ (ε : Poincare4DModern.Core.ControlRadius)
  {M : Type} [inst : MetricSpace M] [inst_1 : SecondCountableTopology M]
  [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {δ_geom : Poincare4DModern.Core.ControlRadius} {K : Set M} {ι : Type}
  (P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
  (OG :
    Poincare4DModern.Core.TwoScaleProp16_1Output P (Poincare4DModern.Core.p1bDeltaOut ε)
      (Poincare4DModern.Core.p1bEtaFill ε))
  (D : Poincare4DModern.Core.P1BDirectPreparedData ε P OG) (H5 : Poincare4DModern.Core.P1BDirectHeight5GropeFamily D),
  Nonempty (Poincare4DModern.Core.P1BDirectSixLevelBodyEnriched D H5)
exit=0 03:51:49Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_extra_dual_L_clear Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:41Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_extra_dual_L_clear visited=52286
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_2A_extra_dual_L_clear : ∀ {ε : Poincare4DModern.Core.ControlRadius} {M : Type}
  [inst : MetricSpace M] [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {δ_geom : Poincare4DModern.Core.ControlRadius} {K : Set M} {ι : Type}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG :
    Poincare4DModern.Core.TwoScaleProp16_1Output P (Poincare4DModern.Core.p1bDeltaOut ε)
      (Poincare4DModern.Core.p1bEtaFill ε)}
  {D : Poincare4DModern.Core.P1BDirectPreparedData ε P OG} {H5 : Poincare4DModern.Core.P1BDirectHeight5GropeFamily D}
  {k : OG.κ} (E : Poincare4DModern.Core.P1BDirectRerootedSixLevelExtra D H5 k),
  Disjoint (Set.range ⇑(D.Q.dual k).framing) (E.T6.Φ '' E.T6.L)
exit=0 03:51:47Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_extra_dual_stage1_slice Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:41Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_extra_dual_stage1_slice visited=52278
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_2A_extra_dual_stage1_slice : ∀ {ε : Poincare4DModern.Core.ControlRadius} {M : Type}
  [inst : MetricSpace M] [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {δ_geom : Poincare4DModern.Core.ControlRadius} {K : Set M} {ι : Type}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG :
    Poincare4DModern.Core.TwoScaleProp16_1Output P (Poincare4DModern.Core.p1bDeltaOut ε)
      (Poincare4DModern.Core.p1bEtaFill ε)}
  {D : Poincare4DModern.Core.P1BDirectPreparedData ε P OG} {H5 : Poincare4DModern.Core.P1BDirectHeight5GropeFamily D}
  {k : OG.κ} (E : Poincare4DModern.Core.P1BDirectRerootedSixLevelExtra D H5 k)
  (r₁ : OAI.DifferentialTopology.Handles.TowerStage OAI.DifferentialTopology.Handles.StageType.uncapped)
  (h₁ : r₁.Outlet → OAI.DifferentialTopology.Handles.Tower),
  E.T6.tower = OAI.DifferentialTopology.Handles.Tower.attach r₁ h₁ →
    Set.range ⇑(D.Q.dual k).framing ∩ E.T6.Φ '' r₁.surface.image =
      (fun v => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' Set.univ
exit=0 03:51:47Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_of_extra1 Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:47Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_of_extra1 visited=70527
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_2A_sixLevelBody_of_extra1 : ∀ (Extra1 : Poincare4DModern.Core.P1BDirectV2Extra1Pred),
  Poincare4DModern.Core.P1BDirectV2Step2Sub1_SixLevelBody Extra1
exit=0 03:51:55Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_step2_of_sub2 Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:47Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_step2_of_sub2 visited=70547
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_2A_step2_of_sub2 : (Poincare4DModern.Core.P1BDirectV2Step2Sub2_Level7BalancedCaps
    fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 => True) →
  Poincare4DModern.Core.P1BDirectV2Step2
exit=0 03:51:55Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_sub2 Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:49Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_sub2 visited=70545
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_sub2 : ∀ {Extra1 : Poincare4DModern.Core.P1BDirectV2Extra1Pred},
  Poincare4DModern.Core.P1BDirectV2Step2Sub2_Level7BalancedCaps Extra1 →
    Poincare4DModern.Core.P1BDirectV2Step2ExtraHyp Extra1
      fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 x_14 => True
exit=0 03:51:57Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_enrichedCaps Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:49Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_enrichedCaps visited=70545
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_2A_step2Extra_of_enrichedCaps : Poincare4DModern.Core.P1BDirectV2Step2A_CapsFromEnrichedHyp →
  Poincare4DModern.Core.P1BDirectV2Step2ExtraHyp (fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 => True)
    Poincare4DModern.Core.P1BDirectV2Step2A_EnrichedExtra2
exit=0 03:51:57Z

$ GATE_SCRATCH=/tmp/gate_p1b_2a coord_lead/tools/gate_file.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean Poincare4DModern.Core.swarm_p1b_2A_step2_of_enrichedCaps Poincare4DModern/Accept/.direct
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D.lean 03:51:55Z sha256=822863d42f0e14543ee7bba6220121f1cbc4b81e18e6a0f2f508cb901c92b61d
WALK root=Poincare4DModern.Core.swarm_p1b_2A_step2_of_enrichedCaps visited=70547
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_2A_step2_of_enrichedCaps : Poincare4DModern.Core.P1BDirectV2Step2A_CapsFromEnrichedHyp →
  Poincare4DModern.Core.P1BDirectV2Step2
exit=0 03:52:03Z
```
