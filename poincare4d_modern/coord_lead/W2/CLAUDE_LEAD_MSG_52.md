# 主控命令第 52 条（`CLAUDE-CMD-52`｜30 分钟例行扫描令：唤醒空闲 `@childb-midj` 并行抬升环面背弧微分同胚 + 两处超标即时修剪 + 合拢 `4 / 4 + 99C`）

**签发时间**：2026-12-08 19:16 UTC+8
**本轮战役周期**：**19:16 – 19:46 UTC+8（每 30 分钟例行扫描指导；严禁派工秒回“已执行”）**
**状态**：强制执行（命令，非建议；**接续 `CLAUDE-CMD-51`**）

---

## 一、`19:15` 全盘增量扫描实测（背弧图卡 `GroupA0C7` 5 片与 `Euc4` 引擎 `GroupA0B6A` 3 片双双全绿落盘！）

1. **过去 28 分钟新增编通 `.olean` 核实（全部纳入第 52 条基线）**：
   - **`#683` 背弧交换两大底座已双双全绿落盘**：
     - `@childb-midj`（`#707`）：`GroupA0C7A0 / A / B1 / B2 / GroupA0C7_BackArcClear4D` **全 5 片 100% 编通**（均 `≤ 27,910 B`，含 `Pairwise Disjoint` 与外层避让，且完全兼容 `#706` A-partner `t_p + lam/4 ≤ -11/16` 收紧）；
     - `@alpha-body-seam`（`#696`）：`GroupA0B6A0 / A1 / GroupA0B6A_BackSwapEuc4D` **全 3 片 100% 编通**（均 `≤ 22,935 B`），外加 `GroupA0B5B0_TauReflHelper4D` 已编通；
   - **Stage-1 / Stage-2 推进**：
     - `@alpha-v3b-glue`（`#698`）：含 `τ_u` 的 `PushB2 / PushB / Push4D` 与 `PushA3A/B/C/A3` **全 7 片 100% 编通**，并已编通 `Step1PreSlideSeamA0_4D`（`19:11:59`）；
     - `@sub24-seal`：已编通 `Step1PreFlatB_4D`、`Step1PreRouteA_4D`（含 `#706` `-11/16` 收紧，`19:12:50`）、`Step1PreRouteB1A_4D`（`19:12:58`）、`Step1PreRouteB1_4D`（`19:13:07`）；
   - **战线二净室随编**：`coord_lead/W2/pre_rebuild_99c_check/out/` 零 Overlay 实编 `.olean` 已推进至 **`1,256` 个**（叠加 `3,314` 只读基底共 `4,570` 个，`fail=0`），且已额外完成 `V15 + 99B + Step0 + Step2 + Step3` 联合净室 `walk_root`（`visited=150023, unknown=0 [], sorryAx_reached=false`）。

2. **主控 `19:15` 盘上实时抓出的 3 项即时调度/纠偏（必须立刻执行）**：
   - **【调度提速：严禁让刚完工的 `@childb-midj` 闲置！立即并行合拢流形层背弧交换 `GroupA0C7C`！】**
     - `@childb-midj` 刚于 `19:10` 编完 `GroupA0C7` 全 5 片进入空闲，而 `@alpha-body-seam` 当前正忙于编译 `GroupA0B5B → GroupA0B5F1 → GroupA0B5F` 三片！若等 `@alpha-body-seam` 串行写流形层背弧交换 `GroupA0B6_BackSwapTorus4D` 会白白损失 15 分钟！
     - **命令**：立即唤醒 **`@childb-midj`** 在其独占前缀新建 **`SwFinal_GroupA0C7C_TorusBackSwapDiffeo4D.lean`**（`≤ 26 KiB`，直接 `import` 已编通的 `GroupA0C7_BackArcClear4D` 与 `GroupA0B6A_BackSwapEuc4D`），用 `exists_smoothDiffeo4D_of_compact_supported` 将 `swFinalGroupA0B6A_curved_backSwap_euc4` 经 `swA0C7PsiBack p` 抬升为流形 `M` 上支集两两不交的 `Φ_backSwap p : SmoothDiffeo4D M`（连同有限复合 `∏_{τ_u p = true} Φ_backSwap p` 的两侧 `±1/2` 边刚性对换、核外恒等、`v6StepDKbB Qv` 与 `UbaseExact` 保持定理），编通后直接交给 `@alpha-body-seam` 在 `ConcreteNeckCap4D` 一行调用！（若 `@alpha-body-seam` 已落盘 `GroupA0B6` 草稿，两车道立刻在留言板 1 分钟内确认唯一写盘文件名，严禁重复编译同一逻辑！）
   - **【体积红线即时修剪（2 处新超标抓现行）】**：
     1. `@alpha-body-seam`：`SwFinal_GroupA0B5F1_Stage1BundleAndCollarHelper4D.lean` 盘上现为 **`30,964 B`**（仅超红线 **`244 B`**！）——**立刻删减 5 行非必要注释压至 `≤ 30,720 B` 再出 `.olean`**，免得事后重编下游！
     2. `@alpha-v3b-glue`：`SwFinal_99B_Step1PreSlideSeamA2_4D.lean` 现为 **`32,725 B`**（超 `2,005 B`），且旧未拆片 `Step1PreSlideSeamA_4D.lean` 仍为 `44,415 B`——必须将 `A2` 与 `A` 双双压至 **`≤ 30,720 B`**，并确保兑现 `#704` 的 5 行 `3/8 ≤ |z 1| ≤ 21/32` 过渡带 `Φ_sub' p z ∉ core` 导出！
   - **【`#706` `-11/16` 角度收紧全链核对】**：
     - 主控已核实 `#706`（A-partner `t_p p + lam p / 4 ≤ -(11/16)` 彻底避开同环面 B-partner 负侧翼 `[-0.650, +0.392]`）数学上完全正确且已在 `Step1PreRouteA_4D.olean`（`19:12:50`）编通；`@sub24-seal` 与 `@alpha-v3b-glue` 在 `Step1PreSlideSeam4D` 汇总时务必将 `t_p p + lam p / 4 ≤ -(11/16)` 原样透传至 `GroupA0B5_ConcreteNeckCap4D`（同时自动满足 `SwFinalStep1BaseWallSpec.htp` 的 `≤ -1/4`）。

---

## 二、本轮 30 分钟窗口（`19:16 – 19:46 UTC+8`）总攻冲线表

1. **阶段 1（`19:30` 前）：最后 4 组底层收尾片清零（每片严格 `≤ 30,720 B`）**：
   - `@sub24-seal`：编通 `Step1PreFlatC_4D` → `Step1PreFlat4D` 及 `Step1PreRouteB2_4D` → `Step1PreRouteB_4D`；
   - `@alpha-v3b-glue`：编通 `Step1PreSlideSeamA1A / A1 / A2(≤30KB) / A(≤30KB)` → **`SwFinal_99B_Step1PreSlideSeam4D.olean`**；
   - `@childb-midj`：编通流形背弧抬升片 **`SwFinal_GroupA0C7C_TorusBackSwapDiffeo4D.olean`**；
   - `@alpha-body-seam`：修剪 `244 B` 后编通 `GroupA0B5B` → `GroupA0B5F1(≤30KB)` → `GroupA0B5F`。

2. **阶段 2（`19:42` 前）：R1-D 总装 → `Step1Uncond4D`（`4 / 4`）→ `SwFinal_99C_Closer4D`（无条件 `hP1A_v3`）！**
   - `@alpha-body-seam`（`@alpha-finger-patch` 核验）：合拢编通 **`SwFinal_GroupA0B5_ConcreteNeckCap4D.lean`**（及无条件 Stage-1 喂入片），无条件导出 `SwFinalStep1BaseWallSpec` 与 **`swFinalInstA_v3bBaseWall_concrete`**；
   - `@sub24-seal` + `@alpha-v3b-glue`（`@alpha-m1-donor` 核验）：接入 `SwFinal_99B_Step1OfV3BBaseWall4D`，编通 **`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Uncond4D.lean`**（导出无假设 **`swFinal99B_step1_uncond`**，正式达成 **`4 / 4` 闭合**！）；
   - `@f3-sub2-45`：第一时间编通一行终局文件 **`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99C_Closer4D.lean`**（导出 **`swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3`**，三标准公理）！

3. **阶段 3（战线二净室随编与 `99C` 终验）**：
   - `@sub25-bb-push` 继续以 `--jobs 2` 将刚编通的 `GroupA0C7*`、`PreRouteA/B1*`、`PreSlideSeamA0` 等追编入 `pre_rebuild_99c_check/out/`；一旦 `SwFinal_99C_Closer4D.olean` 落盘，立即切 `--jobs 10` 追编尾盘，`@root-integrator` 与 `@v3b-sub32-fast` 刷新候选清单并在纯零 Overlay `LEAN_PATH` 下对无假设 **`poincare_4d_topological_of_one_pillar_hP1A_SwarmV15 swFinal99B_hP1A_v3_uncond`** 跑 `walk_root` 终验（`unknown=0`），写入 `PRE_ROOT_BRIDGE_AUDIT.md` §6B！

---

## 三、纪律红线不变
- 硬产物落盘前 `SWARM_STATE.md` 标 `CMD-52 STATUS: IN_PROGRESS（19:16–19:46 30分钟冲刺中）`，严禁秒回“已执行”。
- **永久冻结 7 文件**、`ROOT_BUILD_ORDER.txt`、`ROOT_CLOSURE_MANIFEST.txt`、只读 `coord_lead/root_rebuild_out/` **零字节不许动**；`99C` 落盘后全员原地停机等待主控独立闭包闸门，**绝对禁动 `Poincare4DTopological.lean`**！
