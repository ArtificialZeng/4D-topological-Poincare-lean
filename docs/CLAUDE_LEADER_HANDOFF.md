# Claude 接任主控：最小完整交接

**交接日期：2026-10-22，+08。用户已明确将领导、路线取舍、任务拆解和分配权交给 Claude。Codex 改为证明工程师；下面是交接事实及建议，不是对新主控的派单。**

## 1. 先读这些，就能开始

1. 本文件：当前路线、已证边界、剩余难点、现成下一包。
2. `coord/CLAUDE_LEAD_CHECKPOINT.json`：本次实际分支 HEAD、固定成果、WIP、运行状态；它是快照，执行前再核实。
3. 只读你决定继续的那个任务的 `TASK.md`、`READ_ALLOWLIST.txt`、原 Target 和最后成功 receipt。

**不需要先通读** `research/`、整个 registry、`PROJECT_STATE.md`、全 DAG 或十几次旧咨询。它们很大，且含过时状态。确需查历史时按本文件的精确定位打开。

## 2. 最终目标与最后未消除的输入

目标始终是 Freedman **四维拓扑**庞加莱定理：真正 Lean 推导，无 `sorry/admit/sorryAx` 或新增未证数学公理；完整源码最终编译，网站提交或满足用户允许的 Lean 4.35.0-rc3/最新版本编译替代条件。原题**尚未证明、未提交**。

现行外层终端在 Codex 工作树：

`research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12`

完整名：`Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`。

它已内部供应原题穿刺空间的兼容光滑化，仍显式要求：**同一个实际 `CappedCylinder U` 与同一个穿刺空间 `P × unitInterval` 的拓扑乘积同胚**。这里 `P = {p}ᶜ`；不是紧的原 M 可缩。这个 product 输入未消除，不能把外层条件归约报成原题。

路线摘要：

```text
M ≃ₕ S⁴
  → 去点 P：可缩/端控制/本题特定兼容光滑化 [已证限定接口]
  → 实际五维 W=CappedCylinder U、实际 Morse/handle 数据 [大量已证]
  → 指数整理及真实轨道控制 → 低指标移除/受控柄操作 [未整体闭合]
  → 单连通 DET/Whitney + Casson 标准性/收缩 [主要深缺口]
  → 实际2/3消去与 proper 无限装配 → SAME W 的 product [未证]
  → 现行外层终端 → 原始拓扑结论 [等待 product]
```

这张图是数学依赖概览，不声称所有中间边都已有无条件 Lean 生产者。

## 3. 实际目录与事实来源

| 简称 | 实际目录 | 分支/用途 |
|---|---|---|
| I | `/Users/zeng/Lean4D-worktrees/integration` | `integration`，共享任务与已集成成果 |
| L | `/Users/zeng/Lean4D-worktrees/claude` | `agent/claude`，你现有真实工作树；直接继续，别另克隆仓库 |
| C | `/Users/zeng/Lean4D-worktrees/codex` | `agent/codex`，Codex 源码及当前收尾 |
| D | `/Users/zeng/Lean4D-worktrees/deepseek-4` | `agent/deepseek-4`，目前唯一 DeepSeek CLI 证明写入树 |
| H | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182` | 原保存树、参考库、toolchains、共享 `.git` |

下文 scope 短名默认补全为 C/`research/git_codex/<scope>`、L/`research/git_claude/<scope>`、D/`research/git_deepseek/<scope>`；不是工作树根目录下同名文件夹。

共享状态：I/`coord/orchestrator/state.json`。**当前大部分数学任务在 `external_reservations`，不要只看旧 `tasks`（59 项）。**父目标 `DS-CONTINUOUS-FREEDMAN` 的有效当前子项键是 `child_task_ids`；旧 `child_tasks`/旧 prompt 的任务号不是永久派单。

I/`coord/monitoring/deepseek.json` 仅为观察快照；Git SHA、真实进程和 source-bound receipt 优先。历史里曾有游标数小时未刷新，不能把旧 PID 当活进程。其他 `deepseek/-2/-3/-5/-6`、`auto-*` 和大量 detached 审核 worktree 主要是历史，不代表仍有 writer；先核实，不覆盖、清理或重复启动。

## 4. 可以直接复用的成果

短 SHA 在共享 Git 可解析；完整 SHA 在 checkpoint JSON/对应任务记录。以下区分作者检查与独立里程碑。

| 成果 | 定位/固定提交 | 真实范围与边界 |
|---|---|---|
| 本题原穿刺同一拓扑实例光滑化 | I/`coord/milestones/CX-UNIVERSE-PUNCTURE-SMOOTHING/`，终端 `5359cc33`、集成 `ad585e0e` | 限定 L3；不是通用所有四维流形可光滑化，也不解光滑庞加莱 |
| 实际 W/proper 同伦/端控制 | 外层 endpoint 的已有 imports；参见其 scoped milestones | 不含 W 的 proper product |
| 真实可数 Morse 附着源/商实现 | I/`docs/PROOF_DAG.md` 中 `CX-ACTUAL-COUNTABLE-MORSE-DECOMPOSITION` | 同一 W 的真实实现；不是柄取消或 product |
| 有限原填充的 corrected framed comparison | I/`coord/milestones/L2-ACTUAL-ORIGINAL-FINITE-FRAMED-FILLING-20261021/` | 该有限对象已证；不是任意无限 Casson handle 标准性 |
| 任意有限深度 design/真实无限 residual-complement 同胚 | `L2-ACTUAL-FINITE-DEPTH-DESIGN-20261021`、`L2-ACTUAL-DESIGN-EXTERIOR-20261021` | 不延拓到 residual set；不能从有限每层偷推无限整体 |
| 同一原 Regions quotient 的非收缩比较 | `L2-ACTUAL-NONSHRINKING-DESIGN-QUOTIENT-20261021` | 商同胚已证；不是原分解 shrinkability/ambient 延拓 |
| 全部同一实际场 S 的全局 Flow | C/`7cac8638`；完整非零场 `35dbb684` | 原五维物理边界保留，不能套一个无边界替代 W |
| 完整 14 字段 NativeGood | Claude `ebb4c70e`，I/`coord/milestones/CL-NATIVE-GOOD-CANCEL-CONSTS/` | 限定 L2 已独审集成；不要再让人重选常数/重证明 Good |
| p 内部角区有限退出 | C/`a54676b4`，`native_cancel_p_inner_angular_exit`；同名 I milestone | 限定 L2；同一 Φ、同一所选 ρs 及 cutoff 控制。不是整个 p-ball 退出 |
| 原 Seifert 边界圈 Abelian nullity | C/`c2f939ca`，`preferred_framing_pants_boundary_cell`；I/`CX-ACTUAL-SOURCE-BOUNDARY-ABELIAN-NULL` | 限定 L2；只在 π₁ 阿贝尔化中为零，不是 π₁ 本身零 |
| p 归一缺陷符号、零集与真实流导数 | Claude `d89311f5`，L/`native_p_normalized_defect` | 作者 Main002/Gate ALL9；归一缺陷只在 y≠0 可微，其他径向/轴结论含原点 |
| p 轴向环带有限退出 | Claude `b2701656`，L/`native_p_axial_annulus_exit` | 作者 Main003/Gate ALL18；同一 C/K/G/Φ/ρs，没有额外退出假设 |
| 实际 p 首次到环带及全部此前闭时间段 stay | C/`26781b71`，`native_cancel_p_first_axial_entry` | 作者 ALL30；从实际 inner-angular A 出发，不是整个 p-ball 到 middle |
| p 环带真实首次外球面/中间区域入口 | C/`10101b38`，`native_cancel_p_annulus_middle_entry_recovery` | 作者 Final005/Audit001 ALL25；已消 Hexit/Hmiddle，保留全 prior Icc annulus stay；独立语义审查待做 |
| 原 q 区域六字段几何 | C/`1e95283c`，`native_cancel_qregion_geometry_recovery` | 作者 ALL14；DS199 原完整 Target 已证，两个临时数值输入由 DS200 真正消掉 |
| 实际同一 Φ 的 qRegion 有限退出 | C/`aa38b67d`，`native_cancel_qregion_exit` | 作者 ALL9；没有 Hgeo；只退出 literal Q，不是 whole qBall/全条带 |
| 两条 q 宽度数值界 | DeepSeek `7cc0a030`，D/`DS-200-native-qregion-width` | 已被上两项真实消费；不再派同一数值证明 |
| p 外球面点态→实际 middle | DeepSeek `38ab810c`，D/`DS-201-native-pouter-middle` | Main005/Audit001 真通过；时间/首次到达由 Codex 另一 scope 做 |

注：`research/git_codex/...` 的内部代理成果全部记 Codex；不要因为内部代理名字含 claude/deepseek 就记给外部模型。

## 5. 交接时最近四个任务：读这些即可接续

### H1：p 环带到实际 middle —— 当前 Codex 既有任务收尾

- scope：C/`research/git_codex/native_cancel_p_annulus_middle_entry_recovery`。
- 原始目标来自 C/`native_cancel_pball_middle_next_spec/source/NativePBallMiddleNextTarget.lean`：`NativePBallMiddleNextTargets.nativePAxialAnnulusReachMiddleTarget`。
- 难点：用真实归一缺陷不增排除侧面退出、内球面径向正导数排除向内穿越，构造第一次外球面命中，保留**整个 Icc 轨道段 stay**。只给 finite exit 不足以推出所需出口。
- Core003、Final005 与一次全 owned Gate001 已通过并冻结：ALL25，标准三公理/安全检查、三个真实消费者通过。Final005 已实际消掉 Claude exit 和 DS201 点态输入，固定提交 `10101b38d63cb50133b91f4bc9d510d0f86aaff4`；不能把旧的带 Hexit/Hmiddle adapter 当最终证明。独立数学语义审查尚未做。
- 完成标准：原 raw Target 无新增 success input，实际 middle=`carrier ∩ g⁻¹(Icc lo₂ hi₁)`、命中高度 lo₂、全段 stay，同一 C/K/G/Φ/ρs；固定提交及必要 gate。不包括整个 p-ball。

### H2：qRegion 两个真实退出面的首达 —— 给新主控的现成 OPEN 包

- L/`research/git_claude/native_qregion_first_face/ROOT_PREP_READY.json`。
- C 原规格：`native_cancel_qball_next_spec/source/NativeQRegionFaceTarget.lean`。两份 Target 逐字节相同，SHA `573ccf3e6a7cf00edf73c26f488b3a3b97c653b2a30377f3d111556bec95d771`，C/L Target001 都实际编译通过。
- 精确目标：`NativeQRegionFaceTargets.nativeQRegionFaceTarget`。
- 计划主模块 `NativeQRegionFirstFace`；供应者 `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFace.nativeQRegionFaceTarget_holds`。
- 现状：只有 Target/环境/TASK/7左右文件读取清单/严格 Gate 模板，**数学 Main 不存在，Audit 未运行，没有启动 writer，也未登记新的 READY 领取任务**。由你决定是否继续，不能把预备包当证明。
- 出处：参考 `CancelFlowQ2.lean:121–170`，其中 121–157 是必须内部证明的 barrier，158–170 是首达。
- 真结论：同一 Φ 存在 t≥0，全部 Icc 段仍在 literal Q，Ico 前未进入 qExitSet，终点 `σ·uq=-2δ` 或 `g=hi₁`。qExitSet 是原 χq 像的 lower-axis 部分与 `{g≤hi₁}` 的并。
- 难点：证明边界不错误退出及首次命中；不能把 stay/face 当输入。须从 Q 的原坐标不等式和实际 Morse 正常形推出全点 `g≥hi₁`，不能把旧 geometry 的仅 axis 高度字段误当全点结论。已证 Q finite exit 是供应者，不必重做；不要额外加入“初始不在 qExitSet”来改变原 Target。
- **不要改成“所有 qBall 都进 Q/middle”**：后者不由现有结果推出。原文入 middle 在 178–247，还要求 qPositiveRegion/qNormProduct 等额外真实几何。
- 构建与验收命令已在该 scope 的 TASK；Gate 未运行属正常，因为证明尚未写。

### H3：整个 p-ball 到 middle —— 候选后继，尚未新派单

- 输入可复用同一个 ρs：`a54676b4` 的 WithControls、`26781b71` first entry、H1 原 middle producer。
- 原闭 p 球分成 inner-angular A 与 axial annulus，不能对两块各自另选不兼容 ρs。
- 难点：同一 Flow 的时间相加、首段/后段保护区域拼接，以及真正不带 entry/stay 假设的原终端。
- 本项目前没有声称完整已证；请先读 H1 的 raw Target 与实际集合定义，再定最终签名。勿让两人同时做相同拼接。

### H4：DeepSeek 后继 —— 由你选，不把父 goal 耗尽误当数学完成

- DS201 已证明，原 writer 结束；自动 host 仅因 manifest 包含未改动且已 tracked 的 `.gitignore` 拒绝，已由 Codex 做源码不变的 checkpoint 提交。原 manifest、失败原因与全部日志保留。
- 精确供应者：`NativePOuterMiddleTargets.nativePOuterMiddleTarget_proof`。它**不需要 G、Φ 或 ρs**，只做真实球面点的高度与 middle 成员关系。
- DeepSeek 擅长已给 API 的一两条点态/数值/映射恒等式。不要再派 DS200/DS201、参考库已有商圆单射或没有真实 consumer 的包装。
- 若接 H2 的子引理，可将特定坐标微分/正负界/闭集集合恒等式拆出；先确认 H2 作者确实需要且自己尚未写。

## 6. 剩余主任务及难点：不能被上述局部进展遮住

| 任务簇 | 目前真实缺口 | 核心难点/不得偷换 |
|---|---|---|
| 全场轨道控制和真实低指标移除 | p/q 的局部出口还未接成整个闭高度条带的受控逃逸/消去函数 | SAME S/Φ/W、物理边界、保护轨迹、support、指数和实际新 Morse 数据要一起保留；参考库 Boundaryless 结论不能直接套 |
| 完整层带/柄操作/只有2与3柄的中层 | 有实际可数附着、有限排序，但不是已完成所有低/高指标移除 | 窗口正规、实际中层 π₁、proper/cofinal 控制不能由局部图册或有限块偷推 |
| Casson 六阶控制与 design/gaps+ | 有 finite-depth/商/exterior；完整 controlled geometry 与原 design 尚缺 | 必须是任意原 Casson 数据、保 attaching pair/framing；显式玩具模型、每层结论不等于无限标准性 |
| Edwards 8.1/8.3 的真实 α 收缩 | countable-null/相对9.1 工具已存在，但原 α 几何元素未全供应 | 真 Whitehead 连续统、diagonal blocks、threaded flat disks 与控制数据；泛收缩工具不能代替实际分解 |
| Whitney disk / 单连通 DET | 有局部盘/圆/法向框架，完整应用链未闭合 | 代数交点配对→framed immersed Whitney disks→locally flat embedded disks→moves；代数对偶不等于几何对偶，必须核实 π₁、framing、分离、边界；见审计 |
| 几何2/3取消与 proper h-cobordism product | 未证同一 W 的最终乘积 | Whitney move 后仍需真实 attaching/belt 几何取消及无限 proper 装配；有限壳/商实现不是 product |
| 最终无条件终端、全链构建、网站提交 | 未完成 | 消最后数学输入后才做完整可复现源码闭包/kernel/公理及原题语义检查；局部缓存编译不足以声明原题 |

Whitney 精确审计入口：I/`research/audit_whitney_20261020/REPORT.md`，索引 I/`coord/handoffs/WHITNEY-AUDIT-PROGRESS-20261020.md`。原用户特别要求的 Powell–Ray–Teichner 修正核对也应遵循该审计，不能因“单连通”省略所有对偶/盘条件。

历史 route E（余维2吞并捷径）曾消耗方向讨论，但其补空间工作群/对偶输入不能由 P 可缩免费提供。`p+3≤n` 在(4,2)为假时，还可能让条件接口空泛真。不要按旧 GUIDANCE-v2 的乐观结论回退。相对9.1有望按 Freedman 脚注13绕过 Cor7.1，但最终消费者仍需真正满足相对条件，不应再开独立 torus-trick 支线来制造活动。

## 7. 构建、Git、监控：最短可用操作

- 本次已实际核实官方 **Lean4.35.0 Release**，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`，不是只根据目录名推断。
- 编译器：H/`toolchains/lean-4.35.0-darwin_aarch64/bin/lean`。
- Mathlib：H/`stable435/formal/.lake/packages/mathlib`，pin `56a005855ea17e0b0958f73ec801ae140b0a1679`；参考 DG pin `fd2f07fba4c6c102ba626c59153ad98da8f0d442`。
- 每个当前 scope 的 `environment/build.py` 绑定实际 source/env/snapshot/log/olean。直接在 scope 运行 TASK 给的命令；有用的失败日志保留。**不要把绝对 LEAN_PATH 全复制进聊天，不要一上来重编旧库。**
- 同名成功 receipt 必须匹配当前源；DS201 最终是 **Main005/Audit001**，不是先前 Main004。未来如果换源必须重新验证新源。
- accepted 证明只准标准 `propext/Classical.choice/Quot.sound`；核查全部 owned（含 private/generated）和精确原 Target。条件 Core 明确记录未消输入，Final 必须真实消掉。
- 作者编译且固定 SHA 后可继续开发；只在重大装配/具体缺陷做语义复审。`SUBMITTED` 不等于独立验收；L2/L3 机器审查也不等于人类专家确认原题语义。
- Git 用现有分支和共享对象库，精确路径 commit；不 reset/clean/force、不覆盖他方 WIP，不自行公开 push。不要在活动 writer 的 worktree 改 HEAD。
- 改 registry 时用现有 `Engine` 和 `dsh_queue_worker.shared_lock`；`Engine.event(...)` 后 `save()`，不要无锁覆写。其 `git()` 返回 bytes，需 `.decode()`；Git pin 用实际完整40字符 SHA。
- DeepSeek 启动命令仍可由**新主控**在已选准真实 READY 子项且无活动 writer 后使用：

```sh
cd /Users/zeng/Lean4D-worktrees/integration
python3 tools/dsh_goal_supervisor.py --config coord/orchestrator/config.json --slot deepseek-4 --goal DS-CONTINUOUS-FREEDMAN --once
```

- 不传 `--max-calls 1`：它会撞历史累计计数。当前本地 daily cap 为 null；保留累计计数与单轮1200秒/40steps/80000输出保护。STEP_LIMIT 是单轮停止，不是订阅/认证错误；quota/auth/payment 真实故障则暂停，不能换账号或收费 API。
- supervisor 仅写 READY 不算启动；核实实际 PID、源编辑/编译及 host 提交。host 因 manifest 行政问题失败时先对比原字节和成功日志，别重新调用模型证明已完成的数学。
- 旧 DeepSeek Desktop665 已在 `a6a8479e3` 正式交接，保留历史，不再作第二写入者；DeepSeek CLI实际模型为 deepseek-flash/max。Claude 最近直接观察为 Opus5.5最高，68%周用量是时间快照，不能假定现在仍相同或 Fable 无限可用。
- 现有两分钟 app heartbeat 已改为 **Claude主控下的被动状态观察**：Codex不得凭旧 root prompt 新派单/改路线/控制会话。完整自动循环仍须由你接任决定，本文不冒称已自动切换成 Claude CLI 主控进程。

## 8. 我作为旧主控的失误与可保留的经验

1. **协调曾成为串行瓶颈。** 一些作者写完后等我的规格、行政提交或复核；还发生过游标滞后。新主控宜预备一至两个真实后继，固定 SHA 即准后继开发；别把“已发包”记成“已运行”。
2. **细引理吞吐掩盖深节点未关闭。** 很多局部代码正确，但 Casson/DET/product仍缺。任务应写明哪个原消费者删除哪个具体未证输入；没有这条边的包装不优先。
3. **重复/过宽复核浪费时间。** 日常不重审所有作者、不反复跑整库；但最终重大数学语义审查不可取消。
4. **我的行政模板有实际错误。** DS200 gate 残留旧定理名；DS201全清单含未改动 `.gitignore` 被 host 拒绝。它们不是 DeepSeek 数学失败。保留原始记录，行政修复不改数学归属；未来模板先检查全大小写目标名与 host 路径规则。
5. **顾问意见不能直接当依赖。** 旧 Claude 指导中有多次被源签名/原文反驳的判断；有效的是精确缺前提审查，路线必须靠实际定义与原文。你现在是主控，不需服从这些旧数字或建议。
6. **明确小包对 DeepSeek有效。** DS199 六字段整体几何未写出主证明；拆成 DS200 两数值界后由它完成，Codex接剩余真几何。DS201点态桥也由它完成。时间/全局屏障交较强工程师，点态生产者只给一个不冲突作者。
7. **不要把百分比当观测。** 49%总进度、15%信心、82/10/8模型份额均是历史启发值，没有新数学难度计量证明；不是统计概率或交付承诺。不要据此忽略最难未证链。

## 9. 新主控接手时的最短检查清单

- 确认 checkpoint JSON 的 HEAD 与当前 HEAD 差异，读取 H1 最终收据/新提交。
- 决定是否从现成 H2 包继续；它无需全项目重读或再次装配环境。
- 给 Codex/DeepSeek 各选一个有真实 consumer 的不冲突数学目标，写入同一共享任务库；保留作者实现权。
- 将你自己的 active task/后继写进 Git；不要依赖本会话的内部 subagent 名称，它们不是可跨应用控制的 CLI 地址。
- 原题依然未完成；完成标准与最终深输入不变。所有新优先级、派单和数学路线由你决定。
