# Pillar 1B Direct V2 — Step 3B Unconditional Closure Report (`AGY_P1B_3B`)

- **Lane:** `p1b-3B` (`AGY_P1B_3B`)
- **Target:** `Poincare4DModern.Core.P1BDirectV2Step3Sub2_RoomAndOutletPackaging`
- **Timestamp:** `2026-12-07T03:55Z` (`11:55 GMT+8`, 30 minutes before the `04:25Z` gate cutoff)
- **Status:** **UNCONDITIONALLY CLOSED (`10/10` theorems PASS `gate_file.sh`, `0` hypotheses, `0` warnings, `0` `sorry`, strictly `[propext, Quot.sound, Classical.choice]`)**

---

## 1. Audited Point-Set Strictness Checks (All Fields of `P1BDirectStep3SeparatedCores` Suffice!)

Every potential strictness hazard was checked directly against the definitions in `DiscEmbeddingInterface.lean` and `OAI_SwarmP1BDirect_SkeletonV2_4D.lean`:

1. **`HasControlDiameter` strictness (`<` vs `≤`):**
   - `HasControlDiameter r η A` (`DiscEmbeddingInterface.lean:88`) is strictly `∀ x ∈ A, ∀ y ∈ A, dist (r x) (r y) < η (r x)`.
   - On compact `preCarrier k`, `(x, y) ↦ η (r x) - dist (r x) (r y)` attains a positive minimum `m > 0`, yielding open `m/4`-continuity balls whose union `W_open k ⊇ preCarrier k` still satisfies `HasControlDiameter r (p1bEpsInt ε) (W_open k)` (`swarm_p1b_3B_openThickening_hasControlDiameter`).
2. **Openness of allowed region (`Ω k ∪ range collar ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ`):**
   - `OG.obstacleWExt` is closed (`OG.isClosed_obstacleWExt`), so `Ω k := W_open k ∩ OG.obstacleWExtᶜ` is open.
   - `(SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L) ⊆ H5.U k ⊆ OG.obstacleWExtᶜ`, and for every `u : ClosedD2`, `(SC.F7 k t).disc.disc.core u ∈ OG.obstacleWExtᶜ` (interior `‖u‖ < 1` via `SC.F7_int_avoid_obs`; boundary `‖u‖ = 1` via `F.collar.self_of_nhdsSet` into `Φ '' tower.support ⊆ H5.U k ⊆ OG.obstacleWExtᶜ`, proved in `swarm_p1b_3B_outletDisk_boundary_mem_support`).
   - `range (SC.T6' k).collar.collarMap ⊆ (D.G_W k).stage1.toThickened.thickening ⊆ D.N₀ k`, hence `Ω k ∪ range collar ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ` with no openness requirement on `D.N₀ k`.
3. **Local finiteness (`Ω_lf`):**
   - `P.continuous_r` + `P.proper_r` + `SC.preCarrier_lf` + `HasControlDiameter r (p1bEpsInt ε) (Ω k ∪ range collar)` + canonical anchor point `circleInPlane 1 ∈ attachingCircle` imply `LocallyFinite (fun k => Ω k ∪ range (SC.T6' k).collar.collarMap)` (`swarm_p1b_3B_locallyFinite_of_proper_and_control`).
4. **Outlet room separation (`V_t k t`):**
   - For fixed `k`, `A t := (fun u => extMap (u, 0)) '' OpenD2` has `closure (A t) ⊆ range (SC.F7 k t).disc.disc.core` (by compactness of `ClosedD2`).
   - For `t₁ ≠ t₂`, any `x ∈ closure (A t₁) ∩ A t₂` either has `‖u₁‖ < 1` (contradicting `SC.F7_int_pw`) or `‖u₁‖ = 1` (putting `x ∈ Φ '' tower.support`, contradicting `SC.F7_int_avoid_base`).
   - `exists_separated_open_nbhds_of_closure_disjoint_A8` yields pairwise-disjoint open `V_t k t` avoiding base chart, closed outer collar half, and `OG.obstacleWExt` (`swarm_p1b_3B_build_outlet_rooms_Vt`).
5. **Zero mutable dependencies:**
   - Imports **ONLY** frozen/already-gated modules:
     - `Poincare4DModern.Core.OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D`
     - `Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D`
   - Does NOT depend on `Step3_RoomsAndBudgets4D` (in `p1b-step3` write domain) or `Audit_01_SeamCheck4D` (in `p1b-auditor` write domain).

---

## 2. Deliverables, Post-Build SHA-256 & Timestamps

- **Lean source:** `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean`
- **Direct overlay target:** `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.olean`
- **Post-build `shasum -a 256`:**
  ```
  5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3  Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean
  ```
- **Timestamps (`stat -f '%Sm %N'`, `.lean < .olean`, zero post-build edits):**
  ```
  2026-12-07 11:53:11 Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean
  2026-12-07 11:53:23 Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.olean
  ```
- **Write-domain check:** `git diff --name-only` is empty; only `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean`, its `.direct` `.olean`, and this report were created.

---

## 3. Summary Table of Gated Theorems (`10/10` PASS)

| Theorem (`Poincare4DModern.Core.*`) | Kind | `visited` | Axioms | `sorryAx` / `unknown` / `unsafe` |
| :--- | :--- | --: | :--- | :--- |
| **`swarm_p1b_3B_roomPackaging_uncond`** | **UNCONDITIONAL CLOSURE (`P1BDirectV2Step3Sub2_RoomAndOutletPackaging`)** | **52,430** | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_step3Extra_of_sub1` | Reduction (`3A → Step3ExtraHyp`, 3B discharged) | 52,439 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_step3_of_sub1` | Reduction (`3A → P1BDirectV2Step3`, 3B discharged) | 52,442 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1` | Reduction (`Step1Extra + Step2Extra + 3A → frozen hP1B_v3`) | 81,948 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas` | Reduction (`1A + 1B + 2A + 2B + 3A → frozen hP1B_v3`, 3B discharged) | 81,971 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_exists_separatedCores_of_emptyTerminal` | Non-vacuity witness (`C1` with empty terminals `→ Nonempty P1BDirectStep3SeparatedCores`) | 52,373 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_openThickening_hasControlDiameter` | Unconditional point-set sublemma (open thickening preserving `<`) | 12,943 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_outletDisk_boundary_mem_support` | Unconditional collar boundary matching lemma | 52,270 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_locallyFinite_of_proper_and_control` | Unconditional properness + control local-finiteness lemma | 25,782 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |
| `swarm_p1b_3B_build_outlet_rooms_Vt` | Unconditional Voronoi outlet-room separation lemma | 52,396 | `[propext, Quot.sound, Classical.choice]` | `false / 0 / 0` |

---

## 4. Candidate Gate Request Lines (for `@verifier` to queue into `CLAUDE_GATE_REQUESTS.md`)

```text
2026-12-07T11:55+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean | Poincare4DModern.Core.swarm_p1b_3B_roomPackaging_uncond | 5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3 | [MSG 10 UNCONDITIONAL CLOSURE 1/6, .direct overlay, local visited=52430] 无条件闭合支柱 B 具名子引理 P1BDirectV2Step3Sub2_RoomAndOutletPackaging（0 假设，仅依赖已冻结/已过闸模块 WitnessAndSublemmas4D + OAI_A8_ThreeLevelTowerChart4D，0 warnings，标准三公理，sorryAx=false, unknown=0, unsafe_or_partial=0；.lean 11:53:11 < .olean 11:53:23，无活跃写入者，终编后当场实测 SHA-256；输入结构 P1BDirectStep3SeparatedCores 非空性在空终端情形由同文件 swarm_p1b_3B_exists_separatedCores_of_emptyTerminal 52373 验证）
2026-12-07T11:55+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean | Poincare4DModern.Core.swarm_p1b_3B_step3Extra_of_sub1 | 5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3 | [MSG 10 REDUCTION, .direct overlay, local visited=52439] Step 3 见证链归约（已无条件消去 3B，仅余 3A P1BDirectV2Step3Sub1_PrecontractAndSeparate；0 warnings，标准三公理，无活跃写入者）
2026-12-07T11:55+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean | Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas | 5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3 | [MSG 10 REDUCTION, .direct overlay, local visited=81971] 端到端归约至冻结 Poincare4DModern.Core.hP1B_v3（已无条件消去 3B，仅余 5/6 具名子引理 1A/1B/2A/2B/3A；0 warnings，标准三公理，无活跃写入者）
```

---

## 5. Verbatim `gate_file.sh` Logs (`10/10` PASS)

### 5.1 `swarm_p1b_3B_roomPackaging_uncond`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:53:45Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
'Poincare4DModern.Core.swarm_p1b_3B_openThickening_hasControlDiameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_outletDisk_boundary_mem_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_locallyFinite_of_proper_and_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_build_outlet_rooms_Vt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_roomPackaging_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_step3Extra_of_sub1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_step3_of_sub1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_3B_exists_separatedCores_of_emptyTerminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALK root=Poincare4DModern.Core.swarm_p1b_3B_roomPackaging_uncond visited=52430
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_3B_roomPackaging_uncond : Poincare4DModern.Core.P1BDirectV2Step3Sub2_RoomAndOutletPackaging
exit=0 03:53:51Z
```

### 5.2 `swarm_p1b_3B_step3Extra_of_sub1`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:53:45Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_step3Extra_of_sub1 visited=52439
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_3B_step3Extra_of_sub1 : ∀ {Extra1 : Poincare4DModern.Core.P1BDirectV2Extra1Pred}
  {Extra2 : Poincare4DModern.Core.P1BDirectV2Extra2Pred},
  Poincare4DModern.Core.P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2 →
    Poincare4DModern.Core.P1BDirectV2Step3ExtraHyp Extra1 Extra2
exit=0 03:53:51Z
```

### 5.3 `swarm_p1b_3B_step3_of_sub1`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:53:45Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_step3_of_sub1 visited=52442
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_3B_step3_of_sub1 : (Poincare4DModern.Core.P1BDirectV2Step3Sub1_PrecontractAndSeparate
    (fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 => True)
    fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 x_14 => True) →
  Poincare4DModern.Core.P1BDirectV2Step3
exit=0 03:53:51Z
```

### 5.4 `swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:54:00Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1 visited=81948
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1 : ∀
  {Extra1 : Poincare4DModern.Core.P1BDirectV2Extra1Pred} {Extra2 : Poincare4DModern.Core.P1BDirectV2Extra2Pred},
  Poincare4DModern.Core.P1BDirectV2Step1ExtraHyp Extra1 →
    Poincare4DModern.Core.P1BDirectV2Step2ExtraHyp Extra1 Extra2 →
      Poincare4DModern.Core.P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2 → Poincare4DModern.Core.hP1B_v3
exit=0 03:54:09Z
```

### 5.5 `swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:54:00Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas visited=81971
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas : Poincare4DModern.Core.P1BDirectV2Step1Sub1_Raise2To7 →
  Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5 →
    (Poincare4DModern.Core.P1BDirectV2Step2Sub1_SixLevelBody
        fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 => True) →
      (Poincare4DModern.Core.P1BDirectV2Step2Sub2_Level7BalancedCaps
          fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 => True) →
        (Poincare4DModern.Core.P1BDirectV2Step3Sub1_PrecontractAndSeparate
            (fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 => True)
            fun x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 x_14 => True) →
          Poincare4DModern.Core.hP1B_v3
exit=0 03:54:09Z
```

### 5.6 `swarm_p1b_3B_exists_separatedCores_of_emptyTerminal`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:54:00Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_exists_separatedCores_of_emptyTerminal visited=52373
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_3B_exists_separatedCores_of_emptyTerminal : ∀ {ε : Poincare4DModern.Core.ControlRadius}
  {M : Type} [inst : MetricSpace M] [inst_1 : SecondCountableTopology M]
  [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {δ_geom : Poincare4DModern.Core.ControlRadius} {K : Set M} {ι : Type}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG :
    Poincare4DModern.Core.TwoScaleProp16_1Output P (Poincare4DModern.Core.p1bDeltaOut ε)
      (Poincare4DModern.Core.p1bEtaFill ε)}
  {D : Poincare4DModern.Core.P1BDirectPreparedData ε P OG} {H5 : Poincare4DModern.Core.P1BDirectHeight5GropeFamily D}
  (C1 : Poincare4DModern.Core.P1BDirectOneStoreyCappedTowerV2 D H5),
  (∀ (k : OG.κ), IsEmpty (C1.T6 k).tower.Terminal) → Nonempty (Poincare4DModern.Core.P1BDirectStep3SeparatedCores D H5)
exit=0 03:54:06Z
```

### 5.7 `swarm_p1b_3B_openThickening_hasControlDiameter`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:54:16Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_openThickening_hasControlDiameter visited=12943
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_3B_openThickening_hasControlDiameter : ∀ {M : Type u_1} [inst : MetricSpace M]
  {r : M → Poincare4DModern.Core.HalfLine},
  Continuous r →
    ∀ {η : Poincare4DModern.Core.ControlRadius} {A : Set M},
      IsCompact A →
        Poincare4DModern.Core.HasControlDiameter r η A →
          ∃ W, IsOpen W ∧ A ⊆ W ∧ Poincare4DModern.Core.HasControlDiameter r η W
exit=0 03:54:20Z
```

### 5.8 `swarm_p1b_3B_outletDisk_boundary_mem_support`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:54:16Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_outletDisk_boundary_mem_support visited=52270
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_3B_outletDisk_boundary_mem_support : ∀ {ε : Poincare4DModern.Core.ControlRadius}
  {M : Type} [inst : MetricSpace M] [inst_1 : SecondCountableTopology M]
  [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {δ_geom : Poincare4DModern.Core.ControlRadius} {K : Set M} {ι : Type}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG :
    Poincare4DModern.Core.TwoScaleProp16_1Output P (Poincare4DModern.Core.p1bDeltaOut ε)
      (Poincare4DModern.Core.p1bEtaFill ε)}
  {D : Poincare4DModern.Core.P1BDirectPreparedData ε P OG} {U : OG.κ → Set M} {k : OG.κ}
  (T6 : Poincare4DModern.Core.P1BDirectRerootedSixLevel D U k) (t : T6.tower.Terminal)
  (F :
    Poincare4DModern.Core.SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t)
      (T6.U_mod t))
  {u : ↑Poincare4DModern.Core.ClosedD2}, ‖↑u‖ = 1 → F.disc.disc.core u ∈ T6.Φ '' T6.tower.support
exit=0 03:54:22Z
```

### 5.9 `swarm_p1b_3B_locallyFinite_of_proper_and_control`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:54:29Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_locallyFinite_of_proper_and_control visited=25782
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_3B_locallyFinite_of_proper_and_control : ∀ {M : Type u_1} [inst : MetricSpace M]
  {κ : Type u_2} {r : M → Poincare4DModern.Core.HalfLine},
  Continuous r →
    Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact Poincare4DModern.Core.HalfLine) →
      ∀ {η : Poincare4DModern.Core.ControlRadius} {S A : κ → Set M},
        LocallyFinite S →
          (∀ (k : κ), Poincare4DModern.Core.HasControlDiameter r η (A k)) →
            (∀ (k : κ), (A k ∩ S k).Nonempty) → LocallyFinite A
exit=0 03:54:33Z
```

### 5.10 `swarm_p1b_3B_build_outlet_rooms_Vt`
```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D.lean 03:54:29Z sha256=5aff704253b44804ed21e061823983f9ca37d02813a5459f9e17e824fca008e3
WALK root=Poincare4DModern.Core.swarm_p1b_3B_build_outlet_rooms_Vt visited=52396
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarm_p1b_3B_build_outlet_rooms_Vt : ∀ {ε : Poincare4DModern.Core.ControlRadius} {M : Type}
  [inst : MetricSpace M] [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {δ_geom : Poincare4DModern.Core.ControlRadius} {K : Set M} {ι : Type}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG :
    Poincare4DModern.Core.TwoScaleProp16_1Output P (Poincare4DModern.Core.p1bDeltaOut ε)
      (Poincare4DModern.Core.p1bEtaFill ε)}
  {D : Poincare4DModern.Core.P1BDirectPreparedData ε P OG} {H5 : Poincare4DModern.Core.P1BDirectHeight5GropeFamily D}
  (SC : Poincare4DModern.Core.P1BDirectStep3SeparatedCores D H5) (k : OG.κ),
  ∃ V_t,
    (∀ (t : (SC.T6' k).tower.Terminal), IsOpen (V_t t)) ∧
      (∀ (t : (SC.T6' k).tower.Terminal),
          Disjoint (V_t t) ((SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L))) ∧
        (Pairwise fun t s => Disjoint (V_t t) (V_t s)) ∧
          (∀ (t : (SC.T6' k).tower.Terminal),
              Disjoint (V_t t) ((SC.T6' k).collar.collarMap '' Poincare4DModern.Core.outerCollarClosedHalf)) ∧
            (∀ (t : (SC.T6' k).tower.Terminal), Disjoint (V_t t) OG.obstacleWExt) ∧
              ∀ (t : (SC.T6' k).tower.Terminal) (u : Poincare4DModern.Core.Euc2),
                ‖u‖ < 1 → (SC.F7 k t).disc.disc.extMap (Poincare4DModern.Core.euc2ProdToEuc4 (u, 0)) ∈ V_t t
exit=0 03:54:35Z
```
