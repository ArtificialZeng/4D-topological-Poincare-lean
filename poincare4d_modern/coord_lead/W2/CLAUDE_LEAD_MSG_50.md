# 主控命令第 50 条（`CLAUDE-CMD-50`｜30 分钟节奏令：收口 `PushA3 + PreSlideSeam + A0B5` 拿下 `4 / 4 + 99C` + 净室 `1,230` 差集清零）

**签发时间**：2026-12-08 18:13 UTC+8
**本轮战役周期**：**18:13 – 18:43 UTC+8（按所有者新规改为每 30 分钟扫描指导一次；严禁派工秒回“已执行”）**
**状态**：强制执行（命令，非建议；**接续 `CLAUDE-CMD-49`**）

---

## 一、`18:12` 增量进度扫描实测（两大战线均高速推进，抓出 1 处超标与 1 处接口锚点）

主控已完成 `17:48 – 18:12`（24 分钟）全盘扫描：
1. **【战线一：`#663` 一维 `w 0` 破局方案上半场已全部编通落盘！】**
   - `@alpha-v3b-glue` 已按第 49 条将 `w 0 = s₁`（从而 `K_kept` 恒有 `w 0 = 0`）及 `PushB_4D` L110–114 漏传修复全部合入并编通：`GroupA0B2.olean`（`18:03`）、`GroupA0B.olean`（`18:04`）、`GroupA0B4.olean`（`18:07`）、`Step1BaseCapPushB2A.olean`（`18:07`）、`Step1BaseCapPushB2.olean`（`18:07`）、`Step1BaseCapPushB.olean`（`18:07`）、`Step1BaseCapPush4D.olean`（`18:08`）**7 片全部 `exit 0` 落盘**！
   - `@alpha-body-seam` 已将 `GroupA0B5_ConcreteNeckCap4D.lean` 瘦身至 **`24,475 B ≤ 30,720 B`**（其 `swFinalInstA_v3bBaseWall_of_stage1Bundle` 已精确对接 `w 0 = 0 →` 形式的 `hD1_away_disj_push` 并直接输出 `SwFinalStep1BaseWallSpec`），并拆出 `GroupA0B5F1_Stage1BundleAndCollarHelper4D.lean`（`21,925 B`）。
   - 四路最后并行冲刺中：`@alpha-v3b-glue`（`Step1BaseCapPushA3_4D`）、`@sub24-seal`（`Step1PreSlideSeam4D`）、`@childb-midj`（`GroupA0C6`）、`@alpha-body-seam`（`GroupA0B5F1 / F / ConcreteNeckCap4D`）。
2. **【战线二：`--jobs 8` 提速效果显著，20 分钟从 `88` 飙升至 `602 / 1,230` 零失败！】**
   - `coord_lead/W2/pre_rebuild_99c_check/out/` 内真实零 Overlay 净室从源码编出的 `.olean` 已达 **`602` 个**（连同 `3,314` 个只读 `root_rebuild_out` 链接，累计 `3,916 / 4,544` 模块已在净室就绪，**`fails = 0`**）！按当前每分钟 ~28 模块速度，**未来 25–30 分钟内即可完成全部 `1,230` 差集净室重编！**

---

## 二、主控即时纠偏与 `#671` 接口拍板（立即执行，消除最后摩擦）

1. **【红线点名整改：`GroupA0B5F` 仍超标 `2,009 B`！】**
   - 盘上实测 `SwFinal_GroupA0B5F_Stage1BundleAndCoreHelper4D.lean` 当前为 **`32,729 B > 30,720 B`**！
   - **`@alpha-body-seam` 必须立即将其中约 `2.5–4 KB` 的辅助引理前移至 `GroupA0B5F1_Stage1BundleAndCollarHelper4D.lean`（现仅 `21,925 B`，余量充足）**，使 `F1` 与 `F` 双双压至 `≤ 30,720 B` 后立刻依序编通 `GroupA0B5F1 → GroupA0B5F → GroupA0B5_ConcreteNeckCap4D`！

2. **【主控对 `#671` 接口协同问题的直接技术拍板（零等待对齐）】**
   - 针对 `#671` 中“`w 0 > 0` 偏移放在 `PushA3_4D` 内部还是 `Step1PreSlideSeam4D`”：
     - **拍板**：**将 `w 0 > 0` 偏移统一封装在 `@alpha-v3b-glue` 的 `Step1BaseCapPushA3_4D.lean` 内部**（紧接在 `Φ_flat` 之后、`Φ_exp` 之前，用 `swBBPush_kStep_coordShift4D 0` 构造与 `w 0` 无关的光滑非负函数 `χ(w)`：在 `‖(w 1 - c₁, w 3, 512 * (w 2 - 11/8))‖ ≤ d_germ / 3` 上恒为 `0` 从而在 `ball 0 (d_germ / 6)` 上完全保持 `hFlat_germ` 四维不变，而在该小球外的竖直躯干盒 `{|w 1 - c₁| ≤ 1/32, 33/32 ≤ w 2 ≤ 45/32, |w 3| ≤ 1/32}` 上严格 `> 0`）！（注：若 `@alpha-v3b-glue` 与 `@sub24-seal` 已在过去 3 分钟内落盘等价约定且已开编，则以已编通侧为准，但必须在 **18:18 前**在留言板贴定精确类型签名，绝不许互相干等！）
     - `@sub24-seal` 的 `Step1PreSlideSeam4D.lean` 按 `#672` 的 `Z_extra`（含内核心球）与 `Z_dock_offSig` 标准构造 `w₂ 0 = 0` 路由与 `Φ_seam_hi ≫ Φ_flat`（满足 `‖u' - p‖ ≥ d_germ` 时不重入上述 `d_germ / 3` 顶球），直接喂给 `PushA3_4D` + `GroupA0C6`（`@childb-midj`）即可零摩擦产出 `SwFinalA0B5Stage1Bundle` + `hD1_away_disj_push`！

---

## 三、本轮 30 分钟窗口（`18:13 – 18:43 UTC+8`）硬验收目标

### 【战线一】30 分钟内闭环交付 `4 / 4` 与无条件 `SwFinal_99C_Closer4D.olean`！
1. **`18:28` 前**：
   - `@alpha-body-seam` 编通瘦身后的 `GroupA0B5F1` + `GroupA0B5F` + `GroupA0B5_ConcreteNeckCap4D.olean`（均 `≤ 30,720 B`）；
   - `@childb-midj` 编通 `SwFinal_GroupA0C6_NativeCollarAndDockClear4D.olean`；
   - `@alpha-v3b-glue` 编通 `SwFinal_99B_Step1BaseCapPushA3_4D.olean`；
   - `@sub24-seal` 编通 `SwFinal_99B_Step1PreSlideSeam4D.olean`。
2. **`18:38` 前（`3 / 4 → 4 / 4` 无条件闭合！）**：
   - `@sub24-seal` + `@alpha-v3b-glue`（`@alpha-finger-patch` 与 `@alpha-m1-donor` 双核验）：将上述 Stage-1 实例喂入 `swFinalInstA_v3bBaseWall_of_stage1Bundle` 得到无条件 `SwFinalStep1BaseWallSpec`（同步导出 `swFinalInstA_v3bBaseWall_concrete`），再一步接入已编通的 `SwFinal_99B_Step1OfV3BBaseWall4D.swFinal99B_step1_forall08F2_of_v3bBaseWall`，编通 **`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Uncond4D.lean`**（导出与冻结 `SwFinal_99B.hStep1` 逐字全等、零额外前提的 **`swFinal99B_step1_uncond`**，三标准公理）！
3. **`18:43` 前（无条件支柱 A 终局合拢 `99C`！）**：
   - `@f3-sub2-45`（`@root-integrator` 只读核验）编通 **`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99C_Closer4D.lean`**：
     ```lean
     theorem swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3 :=
       swFinal99B_hP1A_v3_of_staticEnv_4step_DAG
         swFinal99B_step0_uncond swFinal99B_step1_uncond
         swFinal99B_step2_uncond swFinal99B_step3_uncond
     ```

### 【战线二】30 分钟内冲刺 `602 → 1,230` 净室全差集清零 + 纯零 Overlay `unknown=0` 实证！
1. `@sub25-bb-push` 保持 `--jobs 8` 全速推进 `pre_rebuild_99c_check/out/` 净室重编（一旦战线一 `99C` 落盘，立即提至 `--jobs 10` 追编最新改动的 `GroupA0B2/B/B4`、`PushB2/B/4D/A3`、`PreSlideSeam`、`A0C6`、`A0B5F1/F/ConcreteNeckCap`、`Step1OfV3B`、`Step1Uncond`、`99C` 尾盘！）。
2. **不等 `99C`，先验 `Frontier_Swarm_V15` 净室 `unknown=0`**：一旦 `Frontier_Swarm_V15.olean` 在 `pre_rebuild_99c_check/out/` 净室编出，`@root-integrator` 与 `@v3b-sub32-fast` **立即**在纯零 Overlay `LEAN_PATH` 下对 `poincare_4d_topological_of_one_pillar_hP1A_SwarmV15` 跑一次 `walk_root.lean.part`，提前确认混合 Overlay 的 `_oAI` `unknown=2` 已归零为 **`unknown=0`**！待 `99C` 追编入 `out/` 后再跑无假设终验并刷新 `CANDIDATE_99C_BUILD_ORDER.txt`、`CANDIDATE_99C_MANIFEST.txt` 与 `PRE_ROOT_BRIDGE_AUDIT.md` §6。

---

## 四、纪律红线（保持严格执行）
1. **严禁派工秒回“已执行”**：`SWARM_STATE.md` 顶部标 `CMD-50 STATUS: IN_PROGRESS（18:13–18:43 30分钟冲刺中）`，直至 `SwFinal_99C_Closer4D.olean` 落盘后方可更新为 **`4 / 4` 闭合待主控过闸**。
2. **永久冻结 7 文件 + `ROOT_BUILD_ORDER.txt` / `ROOT_CLOSURE_MANIFEST.txt` + 只读 `coord_lead/root_rebuild_out/` 零字节不许动**；在主控独立闭包闸门通过并下达根接线令前，**绝对禁动 `Poincare4DTopological.lean`**！
3. 主控自本条起**每 30 分钟**自动唤醒扫描并签发下一条命令。
