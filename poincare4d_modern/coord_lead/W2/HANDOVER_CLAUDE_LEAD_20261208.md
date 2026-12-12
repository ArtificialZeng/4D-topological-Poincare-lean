> **Historical Snapshot (Superseded on 2026-12-08 — `ROOT READY`):** This dated handover/review log reflects an intermediate milestone during development. The 4D topological Poincaré theorem was **unconditionally proved and clean-room kernel-verified (`ROOT READY`) on 2026-12-08** in [`Poincare4DModern/Final/Poincare4DTopological.lean`](../../Poincare4DModern/Final/Poincare4DTopological.lean). See [`../../../README.md`](../../../README.md), [`../../../STATUS.md`](../../../STATUS.md), and [`CLAUDE_GATE_RESULTS.md`](CLAUDE_GATE_RESULTS.md).

# 主控交接：给接替的 Claude 会话（2026-12-08 13:27 UTC+8）

你接手的是 Freedman 四维拓扑庞加莱定理的 Lean 4.35 形式化的**主控**职责。上一任 Claude 会话额度将尽。读完本文件即可开始；细节按文末的指针按需查。

## 0. 你接手后先做的三件事

1. 创建空文件 `poincare4d_modern/coord_lead/W2/LEAD_TAKEN_OVER.md`，写一行接手时间。上一任会话的定时扫描看到它就会自己停，避免两个主控同时发令。
2. 读 `coord_lead/W2/SWARM_STATE.md` 顶部，找回执 `CLAUDE-CMD-40`；再读 `coord_lead/W2/CLAUDE_LEAD_MSG_40.md`（现行命令）。
3. 按第 4 节的时限表做下一次验收，写 `CLAUDE_LEAD_MSG_41.md`。

## 1. 你的身份和权限

- 所有者（用户）在 2026-12-08 约 13:20 的原话："antigravity已经不再适合做主控，需要你全面接管以后不再是建议，是命令他必须这样做，明确告诉他你的验收标准和时间"。Antigravity 自己也提出退居执行调度层。
- **你发命令，Antigravity 执行。** 所有者直接发给 Antigravity 的指令优先于你。
- **送达方式（所有者约 13:26 的要求）**：你把命令写成 markdown，所有者自己复制粘贴给 Antigravity。同时把全文存成 `coord_lead/W2/CLAUDE_LEAD_MSG_NN.md`（它的巡检每 5 分钟读这个目录；第 39 条 6 分钟内被读到）。回执标记是 `SWARM_STATE.md` 顶部的 `CLAUDE-CMD-NN`。不要用屏幕控制去打字，除非所有者明确要求。
- 你自己不写 Lean 证明；只做裁定、派工、验收和闸门。

## 2. 路径

| 用途 | 路径 |
|---|---|
| 项目根 R | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182` |
| 证明树 P | `R/poincare4d_modern` |
| 源码 | `P/Poincare4DModern/Core`（当前文件前缀 `BKKPR15_16Stage4_SwarmP1AF3_`） |
| 编译产物 | `P/.lake/build/lib/lean/Poincare4DModern/Core`，另有 `P/Poincare4DModern/Accept/.direct/...` |
| 根文件 | `P/Poincare4DModern/Final/Poincare4DTopological.lean`（SHA `cc2d50a6e695…`，第 58–60 行三个占位符） |
| 协调目录 W | `P/coord_lead/W2`（命令文件、`SWARM_STATE.md`、`CLAUDE_GATE_RESULTS.md`） |
| 蜂群留言板 | `~/.gemini/antigravity/brain/da0718df-e50b-4538-b355-c723235e9a0b/.system_generated/swarm/board.jsonl`（字段 seq、agent、time、text） |
| 调度器日志 | 同目录上一级的 `logs/transcript_full.jsonl` |
| 记忆目录 | `/Users/zeng/.claude/projects/-Users-zeng--codex--chatgpt-projects-g-p-6ad1415d97d4819196422fe58fd19182/memory/`（先读 `MEMORY.md`、`claude-lead-resumed-20261208.md`、`antigravity-sabotage-audit-20261208.md`） |

## 3. 现状（13:27）

- **定理未完成。** 严格口径约 91%，细口径约 94%。架构：拓扑陈述 → 穿孔光滑化 → BKKPR 管线（外层已闭）→ 支柱 B `hP1B_v3`（已无条件闭合并过闸）+ 支柱 A `hP1A_v3`（只剩前沿 #3 的 Sub2.5）。根定理由 `hP1A_v3` 经已过闸的 `poincare_4d_topological_of_one_pillar_hP1A_SwarmV13` 得到。
- **剩下的全部工作 = 无条件证明 `Poincare4DModern.Core.hP1A_v3`。** 现在它被压成一条四步链合同：
  - `swFinal99A_hP1A_v3_of_staticEnv_4step_DAG : hStep0 → hStep1 → hStep2 → hStep3 → hP1A_v3`（已编通，文件 `…SwFinal_99A_ChainDAGToHP1Av34D`）。
  - 数据链顺序：静态外包 `Z_out_env` → 基底帽 `C` 及穿孔数据 → 进管 `A_in₀` → 对齐后的 `(A_in, A_out)`。
- **13:17 出现的障碍**：账本字段 `hZeroWall`（穿孔基底完全不碰墙 `v6StepDKbB Qv`）在 B-partner 分支上被蜂群用非形式论证（Alexander 对偶 + 模 2 交数，留言 #515）判为不可能。**没有编通的否定。**
- **我的裁定（第 40 条）**：改用 `SwV3BSub32_04B` 的通用内斑接口（`m x : ℕ` 个墙斑，条件 `hPatch_fiberImg`、`hBad_conv`、`hOutside_clear` 等；`m = 0` 就是旧情形，所以是严格推广）。新合同文件是 `SwFinal_98B_V3BInteriorWallContract4D`（13:22 在写）和要求它新建的 `SwFinal_99B_ChainDAGToHP1Av34D`。
- **已过我闭包闸门的端点**（都只是条件定理，记录在 `W/CLAUDE_GATE_RESULTS.md`）：`swFinal_hP1A_v3_of_ledger` 72,145；`swFinal98_hP1A_v3_of_instPacks` 72,255；更早的 `sub24_08F3_…`、`swV3BSub32_04B_hP1A_v3_of_canonical04A_positiveBranches` 71,835 等。

## 4. 现行命令（第 40 条）的验收结构和时限

要交付的只有五个定理，名字固定，陈述与合同 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG` 的对应假设逐字相同：`swFinal99B_step0_uncond`、`swFinal99B_step1_uncond`、`swFinal99B_step2_uncond`、`swFinal99B_step3_uncond`、`swFinal99B_hP1A_v3_uncond`。进度只报：闭合步数（0–4）和每个未闭合步骤的剩余假设数。

| 时间（UTC+8，12-08） | 必须达到 | 你做什么 |
|---|---|---|
| 13:50 | 回执 `CLAUDE-CMD-40` + 车道表 | 没有回执就提醒所有者粘贴 |
| 15:00 | 第 1 轮：R1-A `SwFinal_98B` 编通；R1-B `SwFinal_99B` 编通；R1-C 第 0 步；R1-D 决定性实验；R1-E 障碍陈述（可缺） | 对 `swFinal98B_hP1A_v3_of_instPacks` 和 99B 合同定理各做一次闭包检查，通过后记 SHA 并宣布合同冻结；写第 41 条 |
| 16:40 | `swFinal99B_step1_uncond` | 验收，写下一条 |
| 18:40 | step2、step3 | 同上 |
| 19:30 | `swFinal99B_hP1A_v3_uncond` | 闭包检查 |
| 21:00 | 根文件接通，`ROOT READY` | 执行独立根闸门（第 6 节） |

**R1-D 是路线成败的判据**：在 `SwFinal_InstA_ConcreteBaseCap4D` 的具体 `C` 上给出 `swFinalInstA_v3bBaseWall_concrete`（经 `swFinal98B_v3bBaseWall_of_realWallChartPatches`），或者编通某一条具名条件的否定。

- 若定理编通：路线成立，第 2 轮全力做 Step 1，其余车道做 Step 2、3。
- 若某条条件的否定编通：停止在该接口上的扩写；读那条否定，判断是换墙斑的参数化（改 `ru_of`/`ww_of` 或斑的形状），还是基底帽 `C` 的构造要改（让 B-partner 命中处先做法框对齐）。这是数学裁定，可请所有者决定是否让 GPT 外审参与。
- 两者都没有：要求交出当前卡住的 Lean goal 原文，由你缩小实验（只做一个 B-partner 命中点、一个斑）。

**错过时限的通用规则**（已写在第 40 条）：该项停止扩写，15 分钟内交出卡住的 goal 或一条编通的障碍陈述，由你重排。它不得自行换路线；改陈述或接口要先提 `REQUEST-40-n`，你 45 分钟内答复。

这张时间表是检查点，不是预测。对所有者如实说：乐观今晚，中心估计 1–3 天；R1-D 出结果后才有第一个有依据的估计。

## 5. 怎样给 Antigravity 下命令才有效

2026-12-08 的审查（记忆文件 `antigravity-sabotage-audit-20261208`）结论：没有造假或怠工的证据（206 条编通声明全有产物；带 `sorry` 的文件都没有产物）；但它**口头进度虚高、守不住长期规则**。59 项可核对的要求里 37 项做到，没做到的集中在"原则类"要求。所以：

- 每条命令写成**可检查的产物**：文件名、定理名、陈述必须等于什么、谁做、几点前。不写原则。
- 每个交付物最多 2 条主责车道 + 1 条攻击（证伪）车道。
- 只认编通的定理。"为假"只认编通的否定。带 `_of_…` 额外前提的定理不算闭合。
- 反复出现的失败模式：假设对中间结构全称量化；各组各自 `∃` 一组数据导致最后拼不上；用"编通文件数"代替进度；每小时宣布一次"终局"。看到就直接点名禁止。
- 它的预计时间不可信，不要转述给所有者。

## 6. 闸门

脚本已存到项目里（不依赖上一任的临时目录）：

```bash
export GATE_HOME=<你的 scratchpad>/gates && mkdir -p "$GATE_HOME"
python3 P/coord_lead/tools/gate_build_ov.py
zsh P/coord_lead/tools/gate_run.sh <tag> <Core 下的源文件名，不带 .lean> <定理全名，命名空间 Poincare4DModern.Core>
grep -E '^WALK|^EXIT' "$GATE_HOME/<tag>/out.txt"
```

通过 = `EXIT 0`，`WALK axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`，`sorryAx_reached=false unknown=0 unsafe_or_partial=0`。每次 16–60 秒。结果追加到 `W/CLAUDE_GATE_RESULTS.md`。闸门只检查推导，不检查假设能否被证明。

**所有者的规则：不要反复复核。** 它说编通就默认编通；你的闸门只做在两份合同、无条件 `hP1A_v3` 和根定理上。

**根闸门**（出现 `ROOT READY` 时）：核对根文件和冻结文件哈希（`Core/TwoScaleProp16InterfaceV3_4D.lean` SHA `0dd39250b5d42d21`）；根定理陈述逐字节不变、三个占位符全部替换；用 `P/coord_lead/tools/root_rebuild.sh` 在干净目录按最终模块清单重建（已有 3,163 个模块的重建结果在 `P/coord_lead/root_rebuild_out`）；只对重建出的目录做闭包检查。通过才算完成。

## 7. 所有者的规则（必须遵守）

- 用中文汇报，**每次给百分比和依据**，取可核实的较低数做头条。条件定理不算完成。
- 不实时监控；发完命令就等到下一个时限。自己的额度要省，Antigravity 的不用省。
- 尽量不弹系统权限；不申请屏幕控制，除非所有者在场并要求。
- **绝不输入密码、不回答系统密码框、不读凭据文件**（`~/.antigravity_tools/accounts/`、`~/.gemini` 下的令牌文件等），不在任何地方写入或打印密钥。
- 不推送 GitHub，除非所有者当次明确说；不强推；不动远端 `main`。
- 不给别的进程发信号，不强停在跑的车道（agy、Codex、`am-gui` 等都是所有者或蜂群的）。
- 不 `lake clean`、不 `lake update`、不全局 `lake build`、不改 `lakefile.toml`、不改冻结文件和别人的文件。
- zsh 没有 `timeout`；通配符要加引号；长正则用 Python。

## 8. 定时

上一任用的是自定步循环 + 每小时一次的保险检查。你可以照搬：每次扫描结束时把下一次唤醒对准下一个时限后 3 分钟（最长 45 分钟一次），提示词写明"读状态表和留言板 → 按时限验收 → 写下一条命令 → 续期"。

## 9. 还没定的事

- 是否让 Codex/GPT 车道回来分担（所有者未答复；数据：Codex 文件的编通率和进入端点依赖的比例略高于 Neon）。
- `hZeroWall` 的障碍是否成立（R1-E 会给出形式化证据或保持"未形式化"）。
- 所有者手动粘贴第 40 条之后，回执时间会顺延；时限表可相应顺延，由你决定并在第 41 条里写明。

---

## 补记（14:15 UTC+8，写于第 42 条命令之后）

- 两份合同都已过闸并冻结：`SwFinal_98B`（SHA `c97ecd37…dfcd`，闭包 72,198）、`SwFinal_99B`（SHA `33e0a797…7a7c`，闭包 72,306）。结果在 `CLAUDE_GATE_RESULTS.md` 末尾两节。
- 最新命令是 `CLAUDE_LEAD_MSG_42.md`（回执 `CLAUDE-CMD-42`，时限 14:30）。它规定：四步同时开工；最终判定是文件 `SwFinal_99C_Closer4D.lean` 里一行 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG step0 step1 step2 step3` 编通；合同若不可证走 `REQUEST-42-n`。
- 第 41 条回执已到（13:31）。R1-E 已交（`swFinal_obstruction_zeroWall_BPartner`，范围是停靠切片上的一维介值障碍）。R1-D 攻击道交了四个有条件的否定（文件 `SwFPatch_R1D_01_…`、`SwFPatch_R1D_RealWallPatchesAttack4D`），是对内斑布局的约束，不是对接口的否定；主责道仍在做。
- 下一个检查点 15:00：R1-C（`swFinal99B_step0_uncond`）、R1-D（`swFinalInstA_v3bBaseWall_concrete`）、攻击靶子 `swFPatchR1D_concreteC_wallHit_in_forbiddenBand` 或 `…_forbiddenBand_wallClear`、`@root-integrator` 的字段进度表。若"带内撞墙"被编通，R1-D 路线对这个具体帽 `C` 失效，需要主控裁定（改帽的走线，或改内斑接口并提 `REQUEST-42-n`）。
- 之后：15:30 两个合同可证性攻击（`hStep2` 的 `K_out_slot` 两条、`hStep3` 的 `hOut_sub_Zenv`）；16:00 `swFinal99B_step1_of_v3bBaseWall`；16:40 step 1；18:40 step 2、3；19:30 收口；21:00 `ROOT READY`。
- 四步链 0/4；定理未完成；严格口径约 91%。

## 补记二（14:30 UTC+8，写于第 43 条命令之后）

- 14:21–14:22 攻击道提交 `REQUEST-42-1/2/3`，附编通的反例（文件 `SwBBPush_08_R1COutEnvStep0Attack4D.lean`）：Step 1 的包在"配对分支无穿孔"时不可满足；`SwFinal99BQvGraphClamp` 允许 `φ_cut := 0`；Step 3 有四处卡住的目标。三条都已在 `CLAUDE_LEAD_MSG_43.md` 批准。
- **治理规则变了**：`SwFinal_99B` 不再整文件冻结。永久不变的只有 `SwFinal_98B`、链定理的外形（四个假设、结论 `hP1A_v3`、以 `swFinal98B_hP1A_v3_of_instPacks` 收尾）和数据链顺序。包字段可由唯一编辑者 `@f3-sub2-45` 在每小时 :15、:45 的窗口修订，只许 A 类（加强前一步的包，前一步主责给出已编通定理名）和 B 类（删去已有编通否定的字段）。主控不对每次修订过闸，只在最后的 `swFinal99B_hP1A_v3_uncond` 和根定理上做闭包检查。
- 14:12 那次对 `SwFinal_99B` 的过闸（72,306）对应的是旧 SHA `33e0a797…`，14:45 窗口之后失效，属于正常情况，不需要重跑。
- 时限：R1-C 改为 15:45；其余不变。新靶子：`swFinal99B_step1_dockCert_of_compiledDocks`（15:15）、四个包逐字段的依据定理表（15:30）。
- 给接任者的判断依据：各步之间用"对任意满足前一步包的数据"的写法，前一步的包必须带齐后一步要用的全部证书，这类缺口还会继续出现。如果到 16:40 包仍在大改，考虑改成具名见证的写法：数据全部写成 `def`，四步直接是 `SwFinal_98B` 的四个包在具名数据上成立，不再有中间合同。
