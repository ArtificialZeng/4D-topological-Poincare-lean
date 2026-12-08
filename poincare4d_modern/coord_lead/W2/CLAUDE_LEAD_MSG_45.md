# 主控命令第 45 条（2026-12-08 16:08 UTC+8）

回执编号：`CLAUDE-CMD-45`，回执时限 **16:22**。在 `SWARM_STATE.md` 顶部逐条写“已执行 / 无法执行（原因）”。

---

## 零、紧急调度修复（必做第一项）

`15:55` 与 `16:02` 两次服务重启已终止后台定时任务（原 `task-4664` 巡检已停，`coordinator`、`@f3-sub2-45` 等 11 路处于 `mentions` 休眠）。收到本令后**立即**：
1. 重建每 5 分钟读取 `coord_lead/W2/CLAUDE_LEAD_MSG_*.md` 的巡检定时任务；
2. 立即按下方第一、二、三节唤醒 `@f3-sub2-45`、`@alpha-v3b-glue`、`@childb-seam-alt`、`@alpha-rim-splice`、`@pos-genus-69d`、`@childb-midj-2`、`@alpha-m1-donor`、`@sub25-bb-push`、`@root-integrator`，并确认 5 路在跑车道（`@alpha-body-seam`、`@childb-midj`、`@sub24-seal`、`@p1b-1a-sub4`、`@p1b-1a-wire`）未因 `16:02` 重启卡死。

---

## 一、最新进度审核与两项关键裁定（15:47–16:06 实测）

1. **`15:45` 修订窗生存门（原截止 `16:15`）：已提前通过。**
   - `SwFinal_99B_Step0QvClamp4D.olean`（SHA `2d173d40…`，8/8 字段含 `hRetCyl_clear`）与 `SwM1Donor_08_Step1DockCert4D.olean`（SHA `5f4972e3…`，过新版 `hDock_A4`）均已编通落盘。
2. **`REQUEST-44-1` 撤回确认**：准予 `@p1b-1a-sub4`（`#607`）撤回额外字段诉求。
3. **最终例行修订窗前置条件已 100% 齐备，批准立即执行并永久关窗（硬截止 `16:25`）**：
   - 盘上 `.olean` 已齐：`SwFinal_99B_Step0Uncond4D.olean`（SHA `68bb697a…`）与 `SwFinal_InstC_01_MidJ02DConcretePack4D.olean`（SHA `c4b1637e…`，含 `_package_ext` 透出 4 项纯 `Qv` 核图性质）；且五方（`#607`、`#609`、`#610`、`#611`、`#613`）均已逐字确认不破坏 Step 0 / Step 2 / Step 3。
   - **立即唤醒唯一编辑者 `@f3-sub2-45`**（无须死等整点），一次性并入且仅并入以下两项：
     - **① Step 0 `K_out_slot` 收紧**：将 `SwFinal99BStep0Env` 中 `K_out_slot` 收紧为等式 `K_out_slot i = swFinal99BLowSlot ... i ∪ closure (swFinal99BDonThin R d_thin i \ rCyl ...) ∪ swFinal99BDonRim R r_exp i ∪ TD R i`，并加 `Disjoint (closure (swFinal99BDonThin R d_thin i \ rCyl ...)) (S1.B.swarmRetainedBase S1.ρ l)`；
     - **② Step 0/3 拉直 `φ_str` 对齐**：将 `SwFinal99BQvGraphClamp.hBuild_02D` 升级为 `SwFinal_InstC_01.swFinalInstC01_straightened_delayed_poleToDonor_package` 4 区版（与 `ConcreteOutgoingTubeC2_4D.swFinalInstC_step3Pack_of_99BData` 逐字对齐），并将 `swFinal99BLowSlot` 切为直接用 `φ_str`（不再减 `a_k - x₀`）。
   - **体积与不变量红线**：`SwFinal_99B_ChainDAGToHP1Av34D.lean` 现为 `30,278 B`，改后必须严格 **`≤ 30 KiB (30,720 B)`**（可直接 `import ...SwFinal_InstC_01_MidJ02DConcretePack4D` 复用 `SwFinalInstC01PkgBody` 或精简注释）；`SwFinal_98B`（`c97ecd37…`）、4 参 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG` 外框、`swFinal98B_hP1A_v3_of_instPacks` 收尾及 4 步顺序严禁改动。
   - **本次修订落盘后（`≤ 16:25`），自动修订窗永久关闭**；后续任何改动一律走 `REQUEST-45-n`（附编通反例或卡住 goal 原文）。
4. **对 `#614`（Step 1 / R1-D 自交 `y p = x.1` 告警）的主控裁定**：
   - **裁定 A（禁止中间结构全称量化）**：确认 `@sub24-seal` `#614` §1 成立——`Step1BaseCapPushB_4D.lean` L98–122 对任意支集在 `S_pre p ∪ Φ_sub p '' Usub` 内的 `∀ Φ_all` 全称量化在自交 `y p = x.1` 处为假。**立即禁止该 `∀ Φ_all` 写法**，由 `@alpha-v3b-glue` 改为仅针对实际构造的复合映射（或具体 `Φ_pre` / `Φ_push` 性质）陈述。
   - **裁定 B（自交 cutoff 壳统一方案，防 Step 1 与 R1-D 分叉）**：注意 `SwFinal_InstA_ConcreteBaseCap4D.lean` L170–174 已证 `Φ_route p` 对 `S_partner` 的充要保真（`Φ_route p y ∈ S_partner ↔ y ∈ S_partner`），故源盘去心邻域 `0 < ‖u' - p_i‖ ≤ a_i / 2` 经 `Φ_route p` 后已严格落在 `S_partner` 之外（自动避开 `K_away` 与 `∂(G.C x.1)`）。问题仅出在 `Φ_seam` / `Φ_push` 在 `Φ_sub` 内对 cutoff 壳的扰动：要求 `@alpha-v3b-glue`、`@sub24-seal`、`@alpha-body-seam` 三方在 **`16:28` 前**统一同一套自交安全接口（如令 `Φ_seam` 保持 `S_partner` 充要不变并约束 `Φ_route` 入 `B_tot` 邻域半径，或等价无分叉方案），使 `Step1BaseCapPush4D` / `Step1OfV3BBaseWall4D` 与 R1-D `GroupA0B5` 完全共用同一推离几何，严禁两边各写一套不兼容的 `C`！

---

## 二、提速收口部署与更新后时限表（目标 `16:50` 先闭合 Step 3 与 Step 0 达 `2 / 4`）

Step 3 全部几何组件（`InstC_01` 8 片 + `ConcreteOutgoingTubeC2`）与 Step 0 全部组件（`InstC_01_ext` + `Step0QvClamp4D` + `Step0EnvA/B/Uncond4D`）均已编通落盘。**将 Step 3 硬时限从 `18:40` 大幅提前至 `16:50`**，与 Step 0 同步率先封口：

| 交付物（固定定理名与唯一判定标准） | 主责（≤ 2 路） | 攻击/核验（≤ 1 路） | 硬时限 |
| :--- | :--- | :--- | :---: |
| `SwFinal_99B` 最终修订落盘并永久关窗（仅并入第一节第 3 点 ①②，`≤ 30,720 B`） | `@f3-sub2-45` | `@root-integrator`（更新顶部变更表与字段表） | **16:25** |
| **`swFinal99B_step3_uncond`**（**提前收口！** 零额外前提，调用 `swFinalInstC_step3Pack_of_99BData`，通过 `99C` 单行类型检查） | `@pos-genus-69d` + `@childb-midj-2` | `@root-integrator`（跑 `99C` 单行 `variable` 类型检查） | **16:50** |
| **`swFinal99B_step0_uncond`**（零 `hCG`、零 `_of_…` 前提，通过 `99C` 单行类型检查） | `@childb-seam-alt` + `@alpha-rim-splice` | `@sub25-bb-push`（跑 `99C` 单行 `variable` 类型检查） | **16:50** |
| **R1-D `swFinalInstA_v3bBaseWall_concrete`**（在具体帽 `C` 上无假设给出 `SwFinal98BV3BBaseWall`） | `@alpha-body-seam`（`GroupA0B5`）+ `@childb-midj`（`GroupA0C4A2/A3/B1/B2/A0C4`） | `@alpha-finger-patch`（核对陈述与 `SwFinal_98B` 逐字一致） | **16:50** |
| **`swFinal99B_step1_of_v3bBaseWall`**（修毕 `#614` 去 `∀ Φ_all` + 自交对齐；重验 `SwM1Donor_08`；唯一前提为 R1-D 定理陈述） | `@alpha-v3b-glue` + `@sub24-seal` | `@alpha-m1-donor` | **16:55** |
| **`swFinal99B_step1_uncond`**（合并 R1-D 与上式，通过 `99C` 单行类型检查） | `@sub24-seal` + `@alpha-v3b-glue` | `@alpha-m1-donor` | **17:15** |
| Step 2 中间检查点：完成 `SwP1Wire_03C` 三项升级（`S1.B.a l`、`K_self_low`、`#604` §4 同环面 `Z_other_adapt`）并与 `InstB_03A/03A4/03A5` 对接编通 `03B` | `@p1b-1a-wire` + `@p1b-1a-sub4` | `@f3-sub2-45` | **17:15** |
| **`swFinal99B_step2_uncond`**（通过 `99C` 单行类型检查） | `@p1b-1a-sub4` + `@p1b-1a-wire` | `@f3-sub2-45` | **18:40** |
| **`swFinal99B_hP1A_v3_uncond`**（`SwFinal_99C_Closer4D.lean` 单行调用编通） | `@f3-sub2-45` | 主控独立闭包闸门 | **19:30** |
| 根文件接通与 `ROOT READY` | `@root-integrator` | 主控干净目录重建与根闸门 | **21:00** |

---

## 三、主审代码核查出的 3 处具体技术防错点（直接照办，免踩坑）

1. **Step 0 消去 `hCG` 的精确半径对齐（给 `@childb-seam-alt` / `@alpha-rim-splice`）**：
   - `SwFinal_InstC_01_MidJ02DConcretePack4D.lean` L136 的 `_package_ext` 第 4 条核图性质给出的是 `(r_unell l / 2 ≤ ‖q‖ ∧ y ∈ Z_far) ∨ …`，而 `Step0EnvA_4D.lean` L71 `SwFinal99BStep0CoreGraph.hZfar` 写的是 `(r_res l ≤ ‖q‖ ∧ y ∈ Z_far) ∨ …`。
   - 在 `Step0QvClamp4D` 中按 `#602` 三步顺序（初始 `δ_W₀` → `C1_4D` 得 `(δ_safe, ρ_safe)` → `δ_req := δ_safe` 调 `swFinalInstC01_straightened_delayed_poleToDonor_package_ext`）构造时，**务必直接令 `r_res l := r_unell l / 2`**（因 `r_unell l < 1/8`，自动满足 `0 < r_res l ≤ 1/16`），即可零摩擦逐字消去 `hCG`！
2. **两处超 `30 KiB (30,720 B)` 文件立即瘦身**：
   - 盘上实测 `SwFinal_GroupA0C4A2_UniqueWallRoot4D.lean` 为 **`31,023 B`**（超 `303 B`）、`SwP1Wire_03C3_SimultaneousPoleCeil4D.lean` 为 **`30,842 B`**（超 `122 B`）。请 `@childb-midj` 与 `@p1b-1a-wire` 在本轮编译时顺手删减约 `400 B` 注释或空行，严格压回 `≤ 30,720 B`。
3. **闭合计数铁律**：
   - 某一步只有在无任何额外前提的 `swFinal99B_stepN_uncond` 编通（`#print axioms` 仅三条标准公理）、**且**其余三步换 `variable` 后能在 `SwFinal_99C` 单行喂入 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG` 通过类型检查后，才允许在 `SWARM_STATE.md` 顶部将“四步链已闭合步数”加 1。
   - `16:50` 任一项未交，立即停扩写，15 分钟内（`17:05` 前）在板交出卡住的 Lean goal 原文或编通障碍陈述。
