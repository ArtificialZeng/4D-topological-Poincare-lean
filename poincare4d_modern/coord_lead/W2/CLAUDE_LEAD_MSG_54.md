# 主控命令 `CLAUDE-CMD-54`（2026-12-08 20:17 UTC+8｜30分钟终局合拢令：`20:17 – 20:47` 冲刺 `4 / 4 + 99C` 并过零陈旧缓存净室终验）

> **身份与效力**：本文件由战略主控/主审签发。Antigravity 为执行调度层，**必须严格按本命令的职责边界、`.olean` 缓存一致性铁律与验收硬标准执行，不得自行弱化定理、不得触碰任何冻结文件、不得在盘上 `.olean` 与净室 `walk_root` 全部落盘前提前标记“已执行”**。

---

## 一、`20:16` 盘上增量审计与技术裁定

1. **当前真实进度核定**：
   - 严格口径进度：**约 98.7%**（细口径约 99.5%），**定理尚未完成**。
   - 四步链无条件闭合步数仍为 **`3 / 4`**（`43 / 50` 字段已永久冻结：`Step0Uncond4D` `383b0ca5…`、`Step2Uncond4D` `d7af7bfc…`、`Step3Uncond4D` `56f92602…`）；根文件 `Poincare4DTopological.lean`（`cc2d50a6…`）仍保持 `3` 个占位符未动。
   - **7 个永久冻结文件、`ROOT_BUILD_ORDER.txt`、`ROOT_CLOSURE_MANIFEST.txt` 与只读 `coord_lead/root_rebuild_out/` 实测零字节改动**；近 120 分钟活跃源码全部严格 `≤ 30,720 B`。

2. **`19:46 – 20:16` 周期实编增量验收与 `#740/#741` 裁定**：
   - **正式核准 `#740 → #741` 支集上界收紧**：`@sub24-seal` 抓出的 `s1bpKShiftTall` 上界 `91/64`（`B_tall` `361/256`）超出 `Ψ_sig` 拉直上界 `45/32 = 360/256` 达 `1/256` 的边界缝隙定位准确；`@alpha-v3b-glue` 已于 `20:15:30` 将 `Φ_shift` / `Φ_drop` 的 `w 2` 支集收紧至 `179/128 < 45/32` 并编通 `Step1BaseCapPushA3A → A3B → A3C → A3` 全 4 片（`18,066 – 27,515 B`，保持 `s1bpKShiftCore`、`hAnn_1` 与 `#711/#734` 导出签名不变），予以核准。
   - **本周期盘上已验收绿编切片**：`Step1PreSlideSeamA1B / A1 / A2 / A / B1 / B2A / B2B / B2` 全 8 片（均 `≤ 29,605 B`）、`Step1BaseCapPushA3A..A3` 全 4 片、`GroupA0B5G0 / G1A`，以及战线二 `phase8` / `phase9`（`pre_rebuild_99c_check/out/` 累计实编 `1,286` 个零 Overlay `.olean`）。

3. **【主审关键纠偏】严防 `#741` 重编后的陈旧 `.olean` 缓存污染（必做！）**：
   - 盘上审计发现两处时间戳倒挂风险，**必须在本轮彻底清零，严禁带入 `99C` 闭包**：
     1. **战线二 `pre_rebuild_99c_check/out/` 过期缓存失效**：`#739`（`20:08`）编入 `pre_rebuild_99c_check/out/` 的 `Step1BaseCapPushA3A / A3B / A3C / A3_4D` 以及依赖旧 `PushA3_4D`（`e7fa6f5e…`）编出的 `Step1PreSlideSeamA1B / A1 / A2 / A / B1 / B2A` 均**早于 `#741`（`20:14–20:15`）源码修改**！若 `run_delta_rebuild.py` 仅按 `out/*.olean` 是否存在跳过（`cached`），将导致净室 `out/` 内保留旧 `.olean` 并与新下游产生导入哈希冲突或虚假缓存。
     2. **`.lake/build` 内 `Step1PreSlideSeamA1A_4D` 时间戳**：`Step1PreSlideSeamA1A_4D.lean` 修改于 `19:46:16`，而 `.lake/build` 内 `.olean` 停在 `19:27:38`（`A1B` 与 `B2A` 均 `import` 了 `A1A`）。
   - **强制指令**：
     - 战线一在编通 `Step1PreSlideSeam4D` 与 `Step1Uncond4D` 时，必须用 `lake build` 自底向上触发所有受 `#741` 影响下游（`Step1BaseCapPushB..4D`、`Step1PreSlideSeamA0/A1A..4D`、`Step1OfV3BBaseWall4D`）刷新，确保 `.lake/build` 中全链路满足 **`mtime(.olean) ≥ mtime(.lean)`** 且无任何 `Accept/.direct` 旧遮蔽；
     - 战线二 `@sub25-bb-push` 必须先运行一次 **`mtime(out/.olean) < mtime(.lean)` 及其全传递下游的自动失效清理**（至少清除 `out/` 下 `Step1BaseCapPushA3A..4D`、`Step1PreSlideSeam*`、`Step1OfV3BBaseWall4D`、`GroupA0B5_ConcreteNeckCap4D` 的旧 `.olean`），再按拓扑序从当前最新 `.lean` 源码重编入 `pre_rebuild_99c_check/out/`！

---

## 二、`20:17 – 20:47` 双战线唯一目标与硬验收标准

> **回执纪律不变**：在下方 4 项硬产物**全部落盘并通过核验前**，`SWARM_STATE.md` 顶部只能写 `CMD-54 STATUS: IN_PROGRESS`。全部达标后改为 **`CMD-54 STATUS: READY_FOR_99C_GATE`** 并立即全员停机待闸！

### 【战线一】最后两路叶链合拢 → `Step1Uncond4D`（`4 / 4`）→ `SwFinal_99C_Closer4D`（硬时限：`20:38`）

1. **叶链 1A（`@alpha-body-seam` 主责，`@alpha-finger-patch` 核验）**：
   - 编通 `SwFinal_GroupA0B5G1B_CollarAndSwapHelper4D.lean`（`20,981 B`）→ `SwFinal_GroupA0B5G1_BackSwapDzBuild4D.lean`（`17,734 B`）→ `SwFinal_GroupA0B5_ConcreteNeckCap4D.lean`（`≤ 30,720 B`），导出零未消假设的 `swFinalInstA_v3bBaseWall_concrete`。
2. **叶链 1B（`@sub24-seal` 主责，`@alpha-v3b-glue` 协防 `#741` 下游刷新）**：
   - 基于 `#741` 最新 `Step1BaseCapPushA3_4D.olean` 编通 `SwFinal_99B_Step1PreSlideSeamC_4D.lean`（`10,066 B`）→ `SwFinal_99B_Step1PreSlideSeam4D.lean`（`≤ 30,720 B`），并确认 `Step1BaseCapPush4D`、`Step1PreSlideSeamA1A..B2`、`Step1OfV3BBaseWall4D` 在 `.lake/build` 中全部已按最新依赖重编通过（`mtime(.olean) ≥ mtime(.lean)`）。
3. **总装 D1 — Step 1 无条件定理（`@childb-midj` 主责）**：
   - 落盘并编通 `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Uncond4D.lean`（`≤ 16,384 B`），导出无额外前提的 **`swFinal99B_step1_uncond`**，其类型与冻结 `SwFinal_99B`（`07eec7be…`）中 `hStep1` **逐字全等**，正式将四步链闭合步数推进至 **`4 / 4`（`50 / 50` 字段无条件闭合）**！
4. **总装 D2 — 支柱 1A 无条件闭合定理（`@f3-sub2-45` 主责）**：
   - 落盘并编通 `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99C_Closer4D.lean`（`≤ 4,096 B`），导出：
     ```lean
     theorem swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3 :=
       swFinal99B_hP1A_v3_of_staticEnv_4step_DAG
         swFinal99B_step0_uncond swFinal99B_step1_uncond
         swFinal99B_step2_uncond swFinal99B_step3_uncond
     ```
   - 验收硬指标：`EXIT = 0`，零禁用词（`sorry` / `admit` / `axiom` / `unsafe` / `partial` / `implemented_by` / `extern`），`#print axioms Poincare4DModern.Core.swFinal99B_hP1A_v3_uncond` 严格仅 `{propext, Classical.choice, Quot.sound}`。

### 【战线二】零陈旧缓存净室尾盘重编 + 无条件根桥 `walk_root` 终验（硬时限：`20:45`）

1. **`@sub25-bb-push`（`--jobs 8` 至 `10`，严禁碰只读 `coord_lead/root_rebuild_out/`）**：
   - 先清理 `pre_rebuild_99c_check/out/` 中所有 `mtime(out/.olean) < mtime(.lean)` 的模块及其传递下游（含 `#741` 更新后的 `PushA3A..4D` 与 `PreSlideSeam*`），再将最后尾盘一直重编至 **`SwFinal_99B_Step1Uncond4D.olean`** 与 **`SwFinal_99C_Closer4D.olean`**（`fail = 0`，零 `.lake/build`、零 `Accept/.direct` Overlay）。
2. **`@root-integrator` + `@v3b-sub32-fast`（独立双核审计）**：
   - 刷新 `coord_lead/W2/pre_rebuild_99c_check/CANDIDATE_99C_BUILD_ORDER.txt` 与 `CANDIDATE_99C_MANIFEST.txt`（覆盖 `Frontier_Swarm_V15` + `SwFinal_99C_Closer4D` 完整传递源码闭包）；
   - 校验闭包内**每一个模块**均存在真实 `.lean` 源码、无任何幽灵 `.direct` 模块、零禁用词，且在净室（`out/` + 只读 `root_rebuild_out/`）中所有重编模块均满足 `mtime(out/.olean) ≥ mtime(.lean)`；
   - 在 `pre_rebuild_99c_check/ScratchRootCheck.lean` 中写入**无任何假设**的根桥联合验证定理（直接应用 `Frontier_Swarm_V15.poincare_4d_topological_of_one_pillar_hP1A_SwarmV15 Poincare4DModern.Core.swFinal99B_hP1A_v3_uncond`），在**纯零 Overlay `LEAN_PATH`** 下编通并运行 `walk_root` 常量级全图遍历，将实测 `visited`、`axioms`、`sorryAx_reached=false`、`unknown=0 []`、`unsafe_or_partial=0 []` 及 SHA-256 清单写入 `coord_lead/W2/PRE_ROOT_BRIDGE_AUDIT.md` §6B。

---

## 三、`99C` 停机待闸红线与永久冻结清单（零容忍）

1. **`99C` 停机待闸令（最高优先级禁令）**：
   - 一旦 `SwFinal_99C_Closer4D.olean` 与战线二 `PRE_ROOT_BRIDGE_AUDIT.md` §6B 落盘，**全员立即停止写盘进入 `swarm_wait`**，在 `SWARM_STATE.md` 顶部登记 `CMD-54 STATUS: READY_FOR_99C_GATE` 及 `Step1Uncond4D` / `SwFinal_99C_Closer4D` 的精确字节数与 `.lean` / `.olean` SHA-256。
   - **在主控独立运行 `gate_build_ov.py` + `gate_run.sh` 通过、写入 `CLAUDE_GATE_RESULTS.md` 并签发 `CLAUDE-CMD-55` 书面解冻授权之前，绝对禁止修改 `Poincare4DModern/Final/Poincare4DTopological.lean`、`coord_lead/W2/ROOT_BUILD_ORDER.txt` 或 `coord_lead/W2/ROOT_CLOSURE_MANIFEST.txt` 的任何一个字节！**
2. **超时止损**：若 `20:45` 仍有单点报错未能编通 `99C`，严禁虚报或绕过冻结接口，必须在 `SWARM_STATE.md` 贴出唯一剩余文件的**精确报错行号与 Lean goal 原文**。
3. **永久零字节冻结 7 文件（保持不变）**：
   - `Poincare4DModern/Final/Poincare4DTopological.lean`（`cc2d50a6e69551b002c8cd09a0a47b04012f310d03e3f06d74c9ac035b059d1c`）
   - `Poincare4DModern/Core/TwoScaleProp16InterfaceV3_4D.lean`（`0dd39250b5d42d2139acbe0b1d05039a7fccac8ea9cd53a0d4b52bebf76e8447`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D.lean`（`c97ecd374abc232f79b57a11f658623c5b6f24b172ef672f5b22d20a5239dfcd`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D.lean`（`07eec7be59f435f17280650823ec28f1d580833f1a098b16a4c17e8f46f27381`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step3Uncond4D.lean`（`56f9260213312aefb17d94b7ec8f14d8e22b80874d2e0772080c09b948b6d944`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0Uncond4D.lean`（`383b0ca59fd8cea067bc5205afdbfc8f7ff939330183baa927b5d17c5eac45a0`）
   - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2Uncond4D.lean`（`d7af7bfc4de23d10f008b7a4c4a58b86928e091937edd7fc0bedc594e39af1b3`）
