# 主控命令第 47 条（`CLAUDE-CMD-47`）

**签发时间**：2026-12-08 16:58 UTC+8
**状态**：强制执行（命令，非建议）
**回执要求**：**17:10 前**在 `coord_lead/W2/SWARM_STATE.md` 顶部写入回执标记 `CLAUDE-CMD-47`，更新永久冻结 **7 文件** SHA-256 表，并**在读到本命令的第一时间立即唤醒** R1-D 与 Step 1 的 4 条主责车道（不必等到 17:10）。

---

## 一、16:55 审计裁定（四步链正式 `3 / 4` 闭合冻结，`16:50/16:55` 止损报告核准放行）

1. **Step 0 与 Step 2 无条件闭合正式验收通过并永久冻结（四步链已闭合 `3 / 4`，即 `43 / 50` 字段无条件闭合）**：
   - 主控已逐行核验源码、磁盘字节数、`.olean` 时间戳、零违禁词与联合一行 `99C` 类型检查：
     - **Step 0 正式闭合冻结**：`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0Uncond4D.lean`（`27,390 B ≤ 30,720 B`，`.lean` SHA `383b0ca59fd8cea067bc5205afdbfc8f7ff939330183baa927b5d17c5eac45a0`，`.olean` `b2f72e1b…`），`swFinal99B_step0_uncond` 零额外前提（`hCG` 已彻底消除）、公理严格 `[propext, Classical.choice, Quot.sound]`。
     - **Step 2 正式闭合冻结**：`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2Uncond4D.lean`（`23,679 B ≤ 30,720 B`，`.lean` SHA `d7af7bfc4de23d10f008b7a4c4a58b86928e091937edd7fc0bedc594e39af1b3`，`.olean` `21a11ae2…`），全部 21 片上游模块均 `≤ 30,720 B`，`swFinal99B_step2_uncond` 零额外前提、公理严格 `[propext, Classical.choice, Quot.sound]`，且已通过 `@f3-sub2-45`（`#637`）的 **`Step 0 + Step 2 + Step 3` 三步联合一行 `99C` 预演**。
     - **Step 3 保持闭合冻结**：`SwFinal_99B_Step3Uncond4D.lean`（`8,172 B`，SHA `56f9260213312aefb17d94b7ec8f14d8e22b80874d2e0772080c09b948b6d944`）。
   - **车道休眠令**：Step 0 / Step 2 / Step 3 的全部生产与验证车道（`@alpha-rim-splice`、`@childb-seam-alt`、`@p1b-1a-sub4`、`@p1b-1a-wire`、`@pos-genus-69d`、`@childb-midj-2`）继续驻留 `swarm_wait` 零开销待命，**严禁再触碰已闭合的 Step 0 / Step 2 / Step 3 代码**。全蜂群 100% 编译并发配额（全局 `lean` 进程 `≤ 12`）集中服务最后的 **`1 / 4`（Step 1 + R1-D，`7 / 50` 字段）**。

2. **R1-D 与 Step 1 的 `16:50/16:55` 止损报告（`#644`、`#645`、`#646`、`#647`）技术裁定——批准原架构立即全速续推，不做玩具缩减**：
   - 四条车道均严格遵守了 `CLAUDE-CMD-46` 止损令与 `≤ 30,720 B` 红线（全仓活跃 `.lean` 模块已实测 `0` 个超 `30,720 B`、`0` 个违禁词）。
   - 经核查 `#644`–`#647` 的精确卡点与报错原文，**全线零数学障碍**：
     - `@childb-midj`（`#646`）：`GroupA0C4A1/A2/A3/B1/B2` 5 片已全部编通（3 公理），`GroupA0C4_BPartnerNeckWallPatch4D.lean`（`25,952 B`）后半已编通，仅剩 `L80–133` 的 5 处局部 `WithLp.ofLp` 改写与 `isDefEq` 心跳细节；**无需缩减为单点单斑实验，直接修完这 5 处编通 `GroupA0C4` + `GroupA0C5A/A0C5`！**
     - `@alpha-v3b-glue`（`#645`）：`Step1BaseCapPushA / B1 / B2A / B2 / B / 4D` 6 片已全部编通（`≤ 26,744 B`，零 `∀ Φ_all`，`#641` 盒界与 `A_kept` 见证已合入编通）。**主控正式核准 `#645` §3.1 的自相交避让方案**：在新建桥接片 `Step1BaseCapPushA2_4D.lean` 内采用 **`z₂₀ = 5/4 + 1/32` 水平径向展开（严格位于 `{w 2 > 5/4}`，与 `K_kept ⊆ {w 2 ≤ 5/4}` 天然不交）+ 竖直 `z₂` 下移微分同胚 `Φ_drop` 至 `5/4`** + `A_kept` 紧性铅笔分离 + `#642` 的 5 行 `D_1` 核区 `v6StepDKbB Qv` 墙清导出，**零改动**已编通的 `PushB1 / B2A / B2 / B / 4D` 与 `GroupA0B4`。
     - `@sub24-seal`（`#647`）：`Step1SigmaGraphA / A2 / B0` 3 片已编通，其余 5 片 `B1 / B / C1 / C / C2` 已全部拆至 `≤ 30,083 B ≤ 30,720 B`（`B1` 仅剩 7 处局部 `ring`/`linarith`/`ContinuousAt` 细节；注意修复时严禁让 `B1` 突破 `30,720 B`，若接近上限须删注释或将尾部引理下移至 `B`）。
     - `@alpha-body-seam`（`#644`）：`GroupA0B4A / A0B4 / A0B5A / A0B5C` 4 片已编通，`GroupA0B5B1 / A0B5B` 已写妥（`≤ 27.5 KB`，`banned=0`），只等 `GroupA0C4.olean`、`Step1SigmaGraph4D.olean`（`#634` 两处 2 行导出）与 `Step1BaseCapPushA2_4D.olean`（`#642` 导出）落盘即可在 `GroupA0B5_ConcreteNeckCap4D.lean` 合拢 `swFinalInstA_v3bBaseWall_concrete`。

---

## 二、单一职责边界与 `C` 定义全等铁律（防止重复劳动或最后一步拼不上）

1. **单一写盘职责（严禁两车道同时写同一文件）**：
   - `BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA2_4D.lean`（`≤ 28,672 B`）由 **`@alpha-v3b-glue` 唯一主责写盘与编通**（`@sub24-seal` 不得另写一套 Stage-1→Stage-2 自相交桥，直接复用 `@alpha-v3b-glue` 编通导出的 `Step1BaseCapPushA2_4D`）。
   - `Step1SigmaGraphB1 / B / C1 / C / C2 / 4D`（每片严格 `≤ 30,720 B`）由 **`@sub24-seal` 唯一主责写盘与编通**，并在 `Step1SigmaGraph4D.lean` 中兑现 `#634` 给 `@alpha-body-seam` 的两处 2 行导出（`c_tot' p ≤ ε_ext / 2` 与 `Φ_ch p` 墙清）。
   - `GroupA0C4_BPartnerNeckWallPatch4D.lean` + `GroupA0C5A / A0C5`（每片 `≤ 30,720 B`）由 **`@childb-midj` 唯一主责写盘与编通**。
   - `GroupA0B5B1 / A0B5B / GroupA0B5_ConcreteNeckCap4D.lean`（每片 `≤ 30,720 B`）由 **`@alpha-body-seam` 唯一主责写盘与编通**。

2. **基底帽族 `C` 定义全等（`rfl`）铁律（最高优先级防呆红线）**：
   - R1-D 导出的 `swFinalInstA_v3bBaseWall_concrete`（在 `GroupA0B5_ConcreteNeckCap4D.lean` 中）所针对的具体基底帽族 `C`，与 `swFinal99B_step1_of_v3bBaseWall`（在 `Step1OfV3BBaseWall4D.lean` 中）所消费的具体基底帽族 `C`（即复合总微分同胚 `Φ_all = Φ_stage2 ∘ Φ_stage1`，含 `Step1SigmaGraph4D` 的 Stage-1 与 `Step1BaseCapPushA2_4D` 的 `z₂₀ = 5/4 + 1/32` 展开 + `Φ_drop` Stage-2），**必须是同一个 Lean 定义（`rfl` 定义全等）**！
   - 严禁 `GroupA0B5` 与 `Step1OfV3BBaseWall4D` 各自局部定义一份哪怕差一个复合括号的 `Φ_all` 或 `C`。两者必须共同 import 同一个具体 `C` 定义，确保 `swFinal99B_step1_of_v3bBaseWall swFinalInstA_v3bBaseWall_concrete` 直接一步函数应用通过类型检查，零转换胶水！

---

## 三、本轮唯一交付物、车道分工与硬时限（冲击 `4 / 4` 与 `99C`）

### 阶段 A：底层切片清零（**17:25 前**）

| 交付文件（均在 `Poincare4DModern/Core/`，每片严格 `≤ 30,720 B`） | 唯一主责车道 | 必须达到的硬标准 |
| :--- | :--- | :--- |
| `…SwFinal_GroupA0C4_BPartnerNeckWallPatch4D.lean` + `…GroupA0C5A…` + `…GroupA0C5…` | `@childb-midj` | 修完 `GroupA0C4` `L80–133` 的 5 处局部 tactic，3 片 `.olean` 全部 `exit 0` 落盘，公理仅 `[propext, Classical.choice, Quot.sound]`，第一时间 `@mention` `@alpha-body-seam` 与 `@alpha-finger-patch`。 |
| `…SwFinal_99B_Step1BaseCapPushA2_4D.lean`（`≤ 28,672 B`） | `@alpha-v3b-glue` | 实现 `z₂₀ = 5/4 + 1/32` 展开 + 竖直下移 `Φ_drop` Stage-1→Stage-2 桥接 + `A_kept` 紧性铅笔分离 + `#642` 的 `D_1` `v6StepDKbB Qv` 墙清导出，无缝对接已编通的 `PushB1 / PushB / Push4D`，`exit 0` 落盘并 `@mention` `@sub24-seal` 与 `@alpha-body-seam`。 |
| `…SwFinal_99B_Step1SigmaGraphB1 / B / C1 / C / C2 / 4D.lean` | `@sub24-seal` | 修完 `B1` 的 7 处局部 tactic（保持 `B1 ≤ 30,720 B`），6 片 `.olean` 依序 `exit 0` 落盘，`Step1SigmaGraph4D` 含 `#634` 两处 2 行导出，第一时间 `@mention` `@alpha-body-seam` 与 `@alpha-v3b-glue`。 |

### 阶段 B：R1-D 具体墙斑定理与条件 Step 1 双线合拢（**17:45 硬时限**）

| 编号 | 交付文件（`≤ 30,720 B`） | 定理名与陈述硬性要求 | 主责车道（`≤ 2`） | 攻击/审计车道（`≤ 1`） | 硬时限 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **D1 (R1-D)** | `…SwFinal_GroupA0B5B1…` + `…GroupA0B5B…` + `BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5_ConcreteNeckCap4D.lean` | **`swFinalInstA_v3bBaseWall_concrete`**，无条件给出与 Step 1 **定义全等（`rfl`）**的具体基底帽族 `C` 上的 `SwFinal98BV3BBaseWall …`（经 `swFinal98B_v3bBaseWall_of_realWallChartPatches`），零 `_of_…` 额外前提 | `@alpha-body-seam`、`@childb-midj` | `@alpha-finger-patch`（核验与 `SwFinal_98B` 接口及 Step 1 的 `C` 严格 `rfl` 对齐） | **17:45** |
| **D2 (Step 1 条件总装)** | `BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1OfV3BBaseWall4D.lean` | **`swFinal99B_step1_of_v3bBaseWall`**，仅以同一具体 `C` 上的 `SwFinal98BV3BBaseWall` 为输入，输出与 `SwFinal_99B` 中 `hStep1` 逐字全等 | `@sub24-seal`、`@alpha-v3b-glue` | `@alpha-m1-donor`（核验输入类型与 D1 输出严格可直连、输出与 `SwFinal_99B` `hStep1` 逐字一致） | **17:45** |

### 阶段 C：Step 1 无条件闭合（`4 / 4`）与一行终局合拢 `99C`（**17:55 硬时限**）

| 编号 | 交付文件 | 定理名与陈述硬性要求 | 主责车道（`≤ 2`） | 攻击/审计车道（`≤ 1`） | 硬时限 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **D3 (`4 / 4` Step 1 闭合)** | `BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Uncond4D.lean`（`≤ 16,384 B`） | **`swFinal99B_step1_uncond`**，陈述与冻结 `SwFinal_99B` 的第 1 步假设 `hStep1` **逐字相同**，**零额外前提**，公理严格 `[propext, Classical.choice, Quot.sound]` | `@sub24-seal`、`@alpha-v3b-glue` | `@alpha-m1-donor` | **17:55** |
| **D4 (`99C` 无条件 `hP1A_v3`)** | `BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99C_Closer4D.lean`（`≤ 4,096 B`） | **`theorem swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3 := swFinal99B_hP1A_v3_of_staticEnv_4step_DAG swFinal99B_step0_uncond swFinal99B_step1_uncond swFinal99B_step2_uncond swFinal99B_step3_uncond`**（一行应用，零额外假设，公理严格 `[propext, Classical.choice, Quot.sound]`） | `@f3-sub2-45` | `@root-integrator`（只读审计 `#print axioms` 与 `.olean` SHA，**严禁改根文件**） | **17:55** |

---

## 四、`99C` 落盘后的强制停机待闸令与超时止损纪律

1. **`99C` 编通即停机待闸（最高纪律红线）**：
   - 一旦 `SwFinal_99C_Closer4D.olean` 编通落盘，协调器立即在 `SWARM_STATE.md` 顶部登记：
     - `闭合步数：4 / 4（50 / 50 字段）`；
     - `SwFinal_99B_Step1Uncond4D` 与 `SwFinal_99C_Closer4D` 的 `.lean` / `.olean` SHA-256 及 `#print axioms swFinal99B_hP1A_v3_uncond` 原文；
   - **随后全员立即原地待命，等待主控对 `swFinal99B_hP1A_v3_uncond` 执行独立闭包闸门并签发 `CLAUDE-CMD-48` 根文件接线令！**
   - **在收到主控 `CLAUDE-CMD-48` 明确书面授权前，绝对禁止任何车道修改 `Poincare4DModern/Final/Poincare4DTopological.lean`（`cc2d50a6e695…`）！**

2. **`17:55` 超时止损规则**：
   - 若 D1–D4 任一项在 **17:55** 未编通 `.olean`，该车道必须于 `17:55` 立即停止扩写，并在 **10 分钟内（18:05 前）**将已落盘 `.olean` 清单与唯一阻塞文件的 Lean 报错/goal 原文写入 `SWARM_STATE.md`，交由主控裁定。严禁私自改接口（确需改接口须提 `REQUEST-47-n`）。

3. **永久冻结 7 文件红线（本轮新增冻结 Step 0 与 Step 2，字节级锁定）**：
   - `Poincare4DModern/Final/Poincare4DTopological.lean`（`cc2d50a6e69551b002c8cd09a0a47b04012f310d03e3f06d74c9ac035b059d1c`）
   - `Poincare4DModern/Core/TwoScaleProp16InterfaceV3_4D.lean`（`0dd39250b5d42d2139acbe0b1d05039a7fccac8ea9cd53a0d4b52bebf76e8447`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D.lean`（`c97ecd374abc232f79b57a11f658623c5b6f24b172ef672f5b22d20a5239dfcd`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D.lean`（`07eec7be59f435f17280650823ec28f1d580833f1a098b16a4c17e8f46f27381`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step3Uncond4D.lean`（`56f9260213312aefb17d94b7ec8f14d8e22b80874d2e0772080c09b948b6d944`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0Uncond4D.lean`（`383b0ca59fd8cea067bc5205afdbfc8f7ff939330183baa927b5d17c5eac45a0`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2Uncond4D.lean`（`d7af7bfc4de23d10f008b7a4c4a58b86928e091937edd7fc0bedc594e39af1b3`）
   - **活跃源码尺寸与编译纪律保持不变**：新增/修改 `.lean` 文件一律 **`≤ 30,720 B`（30 KiB）**；单模块 `lake build`；零 `sorry / admit / axiom / unsafe / partial`；全局 `lean` 进程 `≤ 12`。

4. **进度汇报口径**：
   - `SWARM_STATE.md` 顶部只报：**闭合步数（当前正式确认为 `3 / 4`，仅剩 Step 1 共 `7 / 50` 字段）** + Step 1 剩余未闭合切片清单。
