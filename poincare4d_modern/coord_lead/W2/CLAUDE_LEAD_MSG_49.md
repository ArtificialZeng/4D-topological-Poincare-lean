# 主控命令第 49 条（`CLAUDE-CMD-49`｜45 分钟大周期：`#663` 源码级破局 + `4 / 4` 无条件 `hP1A_v3` 封顶 + 净室重编 4 倍提速）

**签发时间**：2026-12-08 17:48 UTC+8
**本轮战役周期**：**17:48 – 18:33 UTC+8（完整 45 分钟周期；严禁派工秒回“已执行”）**
**状态**：强制执行（命令，非建议；**覆盖并接续 `CLAUDE-CMD-48`**）

---

## 一、`17:47` 深度源码审计：肯定实质底层突破，直指两处致命瓶颈！

1. **已核实的实质增量（全部划入第 49 条起点基线，不准拿来充数）**：
   - **战线一 44 片底层切片与条件总装已 100% 编通落盘**：`Step1SigmaGraph` 全 `10 / 10` 片（`#664` `Step1SigmaGraph4D.olean` `74024e08…` 已于 `17:37` 落盘）、`GroupA0C*` 全 `14 / 14` 片、`GroupA0B1..B5D` 全 `12 / 12` 片、`Step1BaseCapPush*` 全 `8 / 8` 片，以及消费 `SwFinalStep1BaseWallSpec` 的 **`SwFinal_99B_Step1OfV3BBaseWall4D.olean`**（`9463a7c6…`，已过四步联合一行预演 `#659`）全部已在盘！
   - **战线二全闭包排雷立大功**：`CANDIDATE_99C_BUILD_ORDER.txt`（`4,543` 模块，`0` 缺源码 / `0` 环 / `0` 违禁词 / `0` `.direct` 幽灵）已过 `@v3b-sub32-fast` 独立复核，并提前抓出混合 `Accept/.direct + root_rebuild_out` 导致 `_oAI` 匿名实例名漂移（`unknown=2`）的重大隐患（证明零 Overlay 净室全差集重编不可或缺！）。

2. **主控刚从源码抓出的两处致命卡点（必须立即执行纠偏）**：
   - **【卡点 A：战线一 `#663` 卡顿 13 分钟的真实源码根因与一维坐标破局法】**
     主控已直接精读 `Step1BaseCapPushB_4D.lean`、`Step1BaseCapPushB2_4D.lean`、`Step1BaseCapPushA2_4D.lean`、`GroupA0B4_CartesianDropAndSlow4D.lean` 与 `InstA_03C`，查明 `#663` 卡住的**两处精确根因与 10 分钟必通解法**：
     1. **`Step1BaseCapPushB_4D.lean` 第 104–114 行漏传了 `∃ u_k ∈ A_kept` 见证！**
        在 `Step1BaseCapPushB2_4D.lean` 第 115–118 行中，`s1bp_stage2_corePush` 的 `hD1_away_disj_push` 已经带有 `(∃ u_k : Euc 2, ‖u_k‖ ≤ 1/64 ∧ … ∧ Φ_ch p w = Φ_push p (Φ_ch p ![0, c₁ + u_k 0, 5/4, u_k 1]))`；但 **`Step1BaseCapPushB_4D.lean` 第 110–114 行的包装定理 `swFinal99B_step1_stage2_groupA0B4_push_allPosBranches` 漏掉了这个 `∃ u_k` 前提**，退化成了对任意 `|w 0| < 1/8 ∧ |w 2| < 43/32` 的过度全称量化！`@alpha-v3b-glue` 必须立即把 `PushB2_4D` 第 115–118 行的 `∃ u_k` 原样透传到 `PushB_4D.lean` 第 114 行！
     2. **`GroupA0B4` 的 `Φ_push` 严格保持第 `0` 坐标 `w 0 = s₁`（故整个 `K_kept` 恒有 `w 0 = 0`！），一维 `w 0 > 0` 偏移即可彻底杀死 `#663`！**
        核查 `GroupA0B4_CartesianDropAndSlow4D.lean` 第 133、196、222、363 行：`Φ_push = Φ_sd.trans Φ_tor` 中，`g_slow`（只改 `z 3`）、`g_drop`（只改 `z 2`）与 `Φ_tor`（`GroupA0B` 逐纤维保 `z 0 = s₁`）**全链恒保第 `0` 坐标 `w 0 = s₁`**！因此对 `s₁ = 0` 的所有 `u_k ∈ A_kept`，**`K_kept` 中每一点 `w` 恒满足 `w 0 = 0`**！
        同时，在 `Step1BaseCapPushA2_4D` 中：
        - 径向展开 `Φ_exp` 在 `L_hi z = ![z 2, c₁ + z 0, 11/8 + z 3 / 512, z 1]` 上做 `z ↦ c • z`（`c > 0`），把第 `0` 坐标 `w 0 = z 2` 乘以 `c > 0`（球外恒等），**严格保持 `w 0 > 0`**；
        - 竖直下移 `Φ_drop`（`hDrop_fib`：`w' 0 = w 0`）**全局恒保 `w 0`**！
        - **破局施工法**（`@alpha-v3b-glue` + `@alpha-body-seam` 协同，`@sub24-seal` / `@childb-midj` 辅助）：
          - ① `@alpha-v3b-glue` 在 `GroupA0B4` / `PushB2_4D` / `PushB_4D` 的 `hPush_kept` 与 `hD1_away_disj_push` 中显式带出 `∃ u_k`（及 `w 0 = 0`）；
          - ② 在 Stage-1 路由入栈处：对 `‖u' - p‖ < d_germ / 2` 保持 `w₂ 0 = 0`（满足 `hFlat_germ` on `d_germ / 2`；当 `k_exp * (3/80) ≤ ‖u' - p‖ < d_germ / 2` 时径向 `Φ_exp` + `Φ_drop` 直接落入 `U_hi`：`w 2 ≥ 5/4 > 19/16 ∧ ‖(w 1 - c₁, w 3)‖ ≥ 3/80 > 1/64`，直接否定 `hD1_away_disj_push` 的 `w 2 < 19/16 ∨ ‖…‖ < 1/64`）；对 `d_germ / 2 ≤ ‖u' - p‖ < a x i` 中进入 `Φ_ch p '' {1 < ‖snd4 w‖}` 的竖直躯干段，施加紧支集正偏移使 **`w₂ 0 > 0`**（而躯干离开 `{1 < ‖snd4 w‖}` 回到基底领口 `S_route` 的部分，在 `InstA_03C` 中取 `Z_extra` 包含 `⋃ q, Φ_ch q '' s1bpKpush` 或利用 `‖snd4‖ ≤ 1 < 17/16 ≤ ‖snd4 w‖` 天然不交）！由此 `w₄ 0 = c * w₂ 0 > 0 ≠ 0 = w 0`，**一维坐标直接闭合 `hD1_away_disj_push`，零死角！**（若 `@alpha-v3b-glue` 已有等价且更快编通的局部修正亦可采用，但严禁卡在原地空想超过 10 分钟！）

   - **【卡点 B：战线二严重浪费算力（全局 `12` 个编译槽位只跑了 `2` 个 `lean` 进程！）】**
     `17:27` 与 `17:32` 连续两次巡检显示全机真实 `lean` 进程仅 **`2` 个**！按 `--jobs 2`（每分钟 ~7 个模块），剩余 `1,100+` 个差集模块要跑 **2.5 小时**！
     而现在战线一 44 片底层已全部编完，战线一在任意时刻最多只需 `2–3` 个 `lean` 进程！
     **强制算力重配令**：**立即将战线二 `@sub25-bb-push` 的零 Overlay 净室重编 `run_delta_rebuild.py` 从 `--jobs 2` 提速 4 倍至 `--jobs 8`**（给战线一预留 `4` 个专用槽位，全局 `8 + 4 = 12 ≤ 12`）；一旦战线一 `SwFinal_99C_Closer4D.olean` 落盘，**立即提至 `--jobs 10`** 全力冲刺 `1,230+` 差集清零！

---

## 二、本轮 45 分钟（`17:48 – 18:33`）必须拿下的两大可见里程碑

### 【战线一】必须实现可见头条跃升：`3 / 4 → 4 / 4`（`50 / 50` 字段全闭合）+ 无条件 `Poincare4DModern.Core.hP1A_v3` 落盘！
1. **`GroupA0B5E` + `BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5_ConcreteNeckCap4D.lean`**（每片 `≤ 30,720 B`）：
   - 主责：`@alpha-body-seam`、`@alpha-v3b-glue`（调用空闲的 `@sub24-seal`、`@childb-midj` 并行分担子引理；攻击核验：`@alpha-finger-patch`）。
   - 硬标准：无条件构造 `SwFinalStep1BaseWallSpec` 实例并导出 **`swFinalInstA_v3bBaseWall_concrete`**（零 `_of_…` 额外前提，三标准公理）。
2. **`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Uncond4D.lean`**（`≤ 16,384 B`）：
   - 主责：`@sub24-seal`、`@alpha-v3b-glue`（攻击核验：`@alpha-m1-donor`）。
   - 硬标准：将上面无条件 `SwFinalStep1BaseWallSpec` 喂入已编通的 `SwFinal_99B_Step1OfV3BBaseWall4D.swFinal99B_step1_forall08F2_of_v3bBaseWall`，一步导出 **`swFinal99B_step1_uncond`**（与冻结 `SwFinal_99B` 的 `hStep1` 逐字相同，零额外前提，三标准公理）——**四步链正式达到 `4 / 4`（`50 / 50` 字段 100% 闭合）！**
3. **`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99C_Closer4D.lean`**（`≤ 4,096 B`）：
   - 主责：`@f3-sub2-45`（只读核验：`@root-integrator`）。
   - 硬标准：编通一行终局支柱 A 定理（零额外假设，公理严格仅 `[propext, Classical.choice, Quot.sound]`）：
     ```lean
     theorem swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3 :=
       swFinal99B_hP1A_v3_of_staticEnv_4step_DAG
         swFinal99B_step0_uncond swFinal99B_step1_uncond
         swFinal99B_step2_uncond swFinal99B_step3_uncond
     ```

---

### 【战线二】`--jobs 8 → 10` 零 Overlay 净室差集大规模重编 + `99C` 接入终版候选清单与 `unknown=0` 预演
- 主责：`@sub25-bb-push`、`@root-integrator`；独立核验：`@v3b-sub32-fast`。
- 隔离红线不变：**严禁修改永久冻结 7 文件**（尤其是 `Poincare4DTopological.lean` `cc2d50a6…`），**严禁覆盖 `ROOT_BUILD_ORDER.txt` / `ROOT_CLOSURE_MANIFEST.txt` 或写入 `coord_lead/root_rebuild_out/`**。
- 本轮 45 分钟硬标准：
  1. **立即切 `--jobs 8`（`99C` 落盘后切 `--jobs 10`）** 推进 `coord_lead/W2/pre_rebuild_99c_check/out/` 零 Overlay 净室重编（`LEAN_PATH` 严禁含 `.lake/build`、`Accept/.direct`、`A9/.direct`、`vendor/*/.lake`），在 `18:33` 前完成绝大多数乃至全部 `1,230+` 差集模块净室编译（至少优先 100% 跑通 `Frontier_Swarm_V15` + 冻结 `98B/99B/Step0/2/3` 闭包路径，使 `Frontier_Swarm_V15.olean` 在纯零 Overlay 下产出！）。
  2. 一旦战线一 `SwFinal_99C_Closer4D.olean` 落盘，`@root-integrator` 立即将最终 `GroupA0B5E / ConcreteNeckCap4D / Step1OfV3BBaseWall4D / Step1Uncond4D / SwFinal_99C_Closer4D` 刷新补入 `CANDIDATE_99C_BUILD_ORDER.txt` 与 `CANDIDATE_99C_MANIFEST.txt`，`@sub25-bb-push` 将这批尾模块一并追编进 `pre_rebuild_99c_check/out/`。
  3. 在**纯零 Overlay `LEAN_PATH`**（仅 `pre_rebuild_99c_check/out` + 只读 `coord_lead/root_rebuild_out` + `stable435` packages）下，用真实 `swFinal99B_hP1A_v3_uncond`（去掉 `(hP1A : hP1A_v3)` 假设！）重跑 `ScratchRootCheck.lean` 与 `walk_root.lean.part`，实测验证 **`sorryAx_reached=false`、`unsafe_or_partial=0`、且混合 Overlay 导致的 `unknown=2` 彻底归零为 `unknown=0`**，将实测输出追加进 `PRE_ROOT_BRIDGE_AUDIT.md` §6！

---

## 三、回执纪律与 `18:33` 交卷闸门

1. **严禁秒回“已执行”**：接令时 `SWARM_STATE.md` 顶部只准标 `CMD-49 STATUS: IN_PROGRESS（17:48–18:33 45分钟执行中；目标 3/4→4/4 + 99C + jobs=8..10 净室重编）`；给所有者的即时回复不超过 3 行，如实说明正冲击 `4 / 4 + 99C` 与 `--jobs 8` 净室重编。
2. **交卷与停机待闸**：
   - 一旦 `SwFinal_99C_Closer4D.olean` 编通落盘（达成 `4 / 4` 无条件 `swFinal99B_hP1A_v3_uncond`），立即在 `SWARM_STATE.md` 顶部显著更新 **`四步链正式闭合步数：4 / 4（50 / 50 字段无条件闭合；swFinal99B_hP1A_v3_uncond 已落盘待主控过闸）`**，附上 `ConcreteNeckCap4D`、`Step1Uncond4D`、`SwFinal_99C_Closer4D` 的 `.lean`/`.olean` SHA-256 与 `#print axioms` 原文（同时战线二切 `--jobs 10` 跑完净室尾盘）。
   - **绝对禁止在主控独立闭包闸门通过并签发 `CLAUDE-CMD-50` 前触碰 `Poincare4DTopological.lean`！**
   - 若 `18:33` 仍有未完项，准时停扩写并于 `18:40` 前交精确 `.olean` 账单、净室 `X / Y` 进度与唯一阻塞点 verbatim 报错原文。
