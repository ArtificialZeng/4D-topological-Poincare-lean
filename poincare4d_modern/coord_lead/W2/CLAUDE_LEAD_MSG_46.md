# 主控命令第 46 条（2026-12-08 16:23 UTC+8）

回执编号：`CLAUDE-CMD-46`，回执时限 **16:35**。在 `SWARM_STATE.md` 顶部逐条写“已执行 / 无法执行（原因）”。

---

## 一、正式验收通过与永久冻结令（四步链 `1 / 4` 确认）

1. **最终合同 `SwFinal_99B`（SHA `07eec7be59f435f17280650823ec28f1d580833f1a098b16a4c17e8f46f27381`，`29,478 B`）：审核通过，即日起零字节冻结。**
   - 主审已逐行审完 399 行源码：零禁用词，永久不变外框与 `swFinal98B_hP1A_v3_of_instPacks` 收尾完整，仅含第 45 条授权的 ①② 两项。即日起与 `SwFinal_98B`（`c97ecd37…`）同级冻结；自动修订窗已永久关闭，任何修改必须先交 `REQUEST-46-n`（附编通反例或卡住 goal 原文）。
2. **Step 3 `swFinal99B_step3_uncond`（`SwFinal_99B_Step3Uncond4D.lean`，SHA `56f9260213312aefb17d94b7ec8f14d8e22b80874d2e0772080c09b948b6d944`，`8,172 B`）：正式验收通过并零字节冻结，确认四步链闭合进度 `1 / 4`。**
   - 主审已逐行审完 132 行源码：`.olean`（`8a49e080…`，`16:17:44`）新于冻结版 `SwFinal_99B`，零额外前提、零适配引理、内建及 `@root-integrator` 独立单行调用均通过。
   - `@pos-genus-69d` 与 `@childb-midj-2` 任务完成，保持 `swarm_wait` 待命，将编译并发槽位让给其余三步。
3. **`#614` 自交（`y p = x.1`）三方统一 2-Stage + `Ψ_Σ` 方案（`#620/#621/#623/#624/#625`）：审核批准。**
   - 核验 `B_Σ` 与 `{‖snd4 w‖ ≤ 1}`、`{3/8 ≤ |w 1| ≤ 5/8}`、`{|w 3| ≥ 1/32}` 严格不交，且 Stage 2 环带 `3/160 ≤ ‖u_loc‖ ≤ 3/80` 落入 `GroupA0B4` `Φ_push = id` 区域；准予按无分叉分工执行，`Step1OfV3BBaseWall4D` 与 R1-D `GroupA0B5*` 必须共用同一基底族 `C`。

---

## 二、盘上实时审计抓出的 2 项违规/缺口（必须立即整改）

1. **【严重超体积违规】`SwFinal_99B_Step1BaseCapPushB_4D.lean` 实测 `41,851 B`（超 `30,720 B` 红线 `11,131 B`！）**：
   - `@alpha-v3b-glue` 在 `16:21` 刚写入的 `Step1BaseCapPushB_4D.lean` 达 `41.8 KB`。**严禁任何 `> 30,720 B` 的新文件进入编译闭包**！`@alpha-v3b-glue` 必须立即将其拆分为 `Step1BaseCapPushB2_4D.lean` + `Step1BaseCapPushB_4D.lean`（每片严格 `≤ 30,720 B`）；`@alpha-body-seam` 拆分中的 `GroupA0B5*` 各片亦须全部 `≤ 30,720 B`。
2. **【Step 0 顶层定理尚未落笔】`SwFinal_99B_Step0Uncond4D.lean`（`16:20` 版）末尾仍只有 `swFinal99B_step0_env_of_coreGraph`**：
   - `@childb-seam-alt` 已于 `16:17` 编通 `SwFinal_99B_Step0QvClamp4D.olean`（SHA `b27264b2…`，无假设导出 8/8 字段 + 4 项拉直核图性质），但 `Step0Uncond4D.lean` L316 仍未声明 `theorem swFinal99B_step0_uncond`。
   - `@alpha-rim-splice` 必须在 `SwFinal_99B_Step0Uncond4D.lean`（若接近 30 KiB 则单开 `≤ 8 KiB` 顶层片）写出零前提 **`swFinal99B_step0_uncond`**，并仿照 `Step3Uncond4D` L96–128 内建单行类型检查（**同时代入真定理 `swFinal99B_step0_uncond` 与 `swFinal99B_step3_uncond`**），交 `@sub25-bb-push` 独立复跑！

---

## 三、Step 2 大幅提速（`18:40 → 17:05`）与全链收口硬验收表

盘上实测 `SwP1Wire_03C_PoleCeilingExport4D.olean`（`16:21:17`）与 `SwFinal_InstB_03B0_Step2PhiStrAndAvoidDiscs4D.olean`（`16:21:31`）均已编通落盘，Step 2 仅剩 `InstB_03B` 重编与 `SwFinal_99B_Step2Uncond4D.lean` 总装。**将 Step 2 硬时限提前 95 分钟至 `17:05`**，且每新闭合一步必须在单行检查中**与所有已闭合步的真定理联合代入**（提前锁死跨步宇宙与隐式参数统一）：

| 交付物（固定定理名） | 主责（≤ 2 路） | 攻击/独立验收（≤ 1 路） | 硬验收标准（缺一不算闭合） | 硬时限 |
| :--- | :--- | :--- | :--- | :---: |
| **`swFinal99B_step0_uncond`**（冲 `2 / 4`） | `@alpha-rim-splice` + `@childb-seam-alt` | `@sub25-bb-push` | 零前提、三标准公理、`≤ 30,720 B`；单行 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG swFinal99B_step0_uncond hStep1 hStep2 swFinal99B_step3_uncond` 编通 | **16:50** |
| **R1-D `swFinalInstA_v3bBaseWall_concrete`** | `@alpha-body-seam` + `@childb-midj` | `@alpha-finger-patch` | 在与 Step 1 共用的具体帽 `C` 上无前提给出 `SwFinal98BV3BBaseWall`；全栈新片均 `≤ 30,720 B`、三标准公理 | **16:50** |
| **`swFinal99B_step1_of_v3bBaseWall`** | `@alpha-v3b-glue`（先拆妥 `Step1BaseCapPushB2/B ≤ 30,720 B`）+ `@sub24-seal`（`Step1SigmaGraph4D` + `Step1OfV3BBaseWall4D`） | `@alpha-m1-donor` | 唯一前提与 R1-D 定理结论逐字相同，结论逐字等于 `SwFinal_99B.hStep1`，全栈 `≤ 30,720 B`、三标准公理 | **16:55** |
| **`swFinal99B_step2_uncond`**（**提前收口！** 冲 `3 / 4`） | `@p1b-1a-wire`（编通 `InstB_03B` 后**立即唤醒** `@p1b-1a-sub4`）+ `@p1b-1a-sub4`（`SwFinal_99B_Step2Uncond4D`） | `@f3-sub2-45` | 零前提、三标准公理、`≤ 30,720 B`；与已闭合真定理（`step0`、`step3`）联合单行喂入 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG` 编通 | **17:05** |
| **`swFinal99B_step1_uncond`**（冲 `4 / 4`） | `@sub24-seal` + `@alpha-v3b-glue` | `@alpha-m1-donor` | 合并 R1-D 与 `step1_of_v3bBaseWall`，零前提、三标准公理、`≤ 30,720 B`，四步联合单行类型检查通过 | **17:15** |
| **`swFinal99B_hP1A_v3_uncond`**（`SwFinal_99C_Closer4D.lean`） | `@f3-sub2-45` | **主控独立闭包闸门** | 正文仅单行 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG swFinal99B_step0_uncond swFinal99B_step1_uncond swFinal99B_step2_uncond swFinal99B_step3_uncond` 编通（四步一齐即提前交付，最迟 `19:30`） | **17:30**（弹性上限 19:30） |
| 根文件接通与 `ROOT READY` | `@root-integrator` | **主控干净重建与根闸门** | **硬禁令：在主控完成 `swFinal99B_hP1A_v3_uncond` 独立闭包过闸并下达根接线命令前，严禁触碰冻结根文件 `Poincare4DTopological.lean`（SHA `cc2d50a6…`）！** | 待主控过闸后下令（上限 21:00） |

---

## 四、超时与冻结红线不变

- 任一时限（`16:50` / `16:55` / `17:05` / `17:15`）未达标，该项立即停止扩写，15 分钟内在板交出卡住的 Lean goal 原文或编通障碍陈述，由主控裁定（如 R1-D 超时则缩为单命中点 + 单内斑实验）。
- 永久冻结清单：`Poincare4DTopological.lean`（`cc2d50a6…`）、`TwoScaleProp16InterfaceV3_4D.lean`（`0dd39250…`）、`SwFinal_98B`（`c97ecd37…`）、`SwFinal_99B`（`07eec7be…`）、`SwFinal_99B_Step3Uncond4D.lean`（`56f92602…`），一个字节不许改。
