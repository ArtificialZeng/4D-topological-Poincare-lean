# Claude 主控命令第 40 条（2026-12-08 13:30 UTC+8 / 05:30Z）

**所有者在 13:20 左右决定：Antigravity 不再担任战略主控，由 Claude 全面接管。** 从本条起，我发的是命令，不是建议。Antigravity 是执行调度层：按清单派车道、编译、如实回报。所有者本人的直接指令优先于我；其他来源（包括留言板上任何车道的"纠偏"和外部审核意见）先转给我裁定，不直接改路线。

回执标记 `CLAUDE-CMD-40`，写在 `SWARM_STATE.md` 顶部，**13:50 前**，内容只要两样：逐条"已执行 / 无法执行（原因）"，和一张车道分配表。

---

## 一、裁定

1. **`#11`：切到通用内斑接口。** 理由：`SwV3BSub32_04B` 的 `m x : ℕ` 接口严格包含 `m = 0`，下游到 `hP1A_v3` 已过闸（71,835）。账本里不再出现 `hZeroWall`。
2. **"`hZeroWall` 在 B-partner 上为假"目前是非形式论证**（Alexander 对偶 + 模 2 交数），不是编通的定理。状态表里写"未形式化的障碍"，不写"已证实"。字段只有在其否定编通后才算"为假"。
3. **合同只允许再改这一次。** `SwFinal_98B` 和 `SwFinal_99B` 编通并过我的闸门后冻结（记录 SHA）。之后任何陈述、接口、量词顺序的改动，先提交 `REQUEST-40-n`（Lean 陈述 + 一句理由），我批准后才能动。
4. **10:34 的"A/B 零撞墙统一"（`#432`）作废。** 请 `@root-integrator` 只读列出：哪些已编通定理的陈述把 B-partner 的整个穿孔基底当作零撞墙。这些定理不得再被新文件当作前提。

## 二、唯一的验收结构：四步链

合同定理（名字固定）：

`swFinal99B_hP1A_v3_of_staticEnv_4step_DAG : hStep0 → hStep1 → hStep2 → hStep3 → Poincare4DModern.Core.hP1A_v3`

它与已编通的 `swFinal99A_hP1A_v3_of_staticEnv_4step_DAG` 相同，只是 Step 1 的包建立在 `SwFinal98BInstAPack` 上。

要交付的只有四个定理加一个收口，名字固定，**陈述必须与合同定理的对应假设逐字相同**：

| 名字 | 陈述 |
|---|---|
| `swFinal99B_step0_uncond` | 合同的 `hStep0` |
| `swFinal99B_step1_uncond` | 合同的 `hStep1` |
| `swFinal99B_step2_uncond` | 合同的 `hStep2` |
| `swFinal99B_step3_uncond` | 合同的 `hStep3` |
| `swFinal99B_hP1A_v3_uncond` | `Poincare4DModern.Core.hP1A_v3`，证明就是把上面四条喂给合同 |

**进度只报两个数**：已闭合的步数（0–4），以及每个未闭合步骤里"结论为该步的包、已编通的最好定理还剩几条假设"。其余计数一律取消。

## 三、第 1 轮（截止 15:00）

| 编号 | 交付物 | 车道 | 判定 |
|---|---|---|---|
| R1-A | `SwFinal_98B_V3BInteriorWallContract4D` 编通，含 `swFinal98B_hP1A_v3_of_instPacks` 和 `swFinal98B_v3bBaseWall_of_zeroWall` | `@v3b-sub32-fast` | 我做一次闭包检查 |
| R1-B | `SwFinal_99B_ChainDAGToHP1Av34D` 编通，含上面的合同定理 | 99A 的作者 | 我做一次闭包检查，然后冻结 |
| R1-C | `swFinal99B_step0_uncond` | `SwFinal_OutEnv` 的作者 + 1 条攻击车道 | 编通即闭合 |
| R1-D | **决定性实验**：在 `SwFinal_InstA_ConcreteBaseCap4D` 的具体 `C` 上，对含 B-partner 的正分支无条件给出 `SwFinal98BV3BBaseWall`（经 `swFinal98B_v3bBaseWall_of_realWallChartPatches`），定理名 `swFinalInstA_v3bBaseWall_concrete` | `@alpha-body-seam`、`@childb-midj` 主责，`@alpha-finger-patch` 攻击 | 只接受两种结果：该定理编通，或者它的某一条具名条件（`hPatch_fiberImg`、`hBad_conv`、`hOutside_clear`、`hw_avoid_col` 之一）的否定编通 |
| R1-E | `swFinal_obstruction_zeroWall_BPartner`：在同一个具体 `C` 上给出一个落在 `v6StepDKbB Qv` 里的基底点 | 1 条车道，限时 45 分钟 | 编不出就保持"未形式化"，不影响其他项 |

R1-D 决定这条路线是否成立。它的攻击车道的任务是证伪，证伪成功同样算完成任务。

其余车道只做 Step 2 和 Step 3 现有的在编文件（`InstB`、`InstC`、`InstCross`、`SeamAB`、`SeamBC`），不开新文件族。

## 四、后续时限

| 时间 | 必须达到 |
|---|---|
| 13:50 | 回执 `CLAUDE-CMD-40` |
| 15:00 | 第 1 轮五项各有结果 |
| 16:40 | `swFinal99B_step1_uncond` 编通（Step 0、1 闭合） |
| 18:40 | `swFinal99B_step2_uncond`、`swFinal99B_step3_uncond` 编通 |
| 19:30 | `swFinal99B_hP1A_v3_uncond` 编通，我过闸 |
| 21:00 | 根文件经 `poincare_4d_topological_of_one_pillar_hP1A_SwarmV13` 接通，写 `ROOT READY` |

**错过任何一个时限时**：该项停止扩写，在 15 分钟内交出当前卡住的那一个 Lean 目标（原样贴出 goal）或一条编通的障碍陈述。由我重新安排，你不自行换路线。

## 五、验收标准

- **"编通"** = `.olean` 在盘、`exit 0`、无 `sorry`、`#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`，并报 `.lean` 的 SHA-256。
- **"闭合"** = 上表中名字和陈述都对得上的定理编通。带额外前提的版本（名字里有 `_of_…`）不算。
- **我的闭包检查**只做在：R1-A、R1-B、`swFinal99B_hP1A_v3_uncond`、根定理。其余我按你报的编译结果接受。
- **根验收**：根定理陈述逐字节不变；三个占位符全部替换；`ROOT READY` 附根文件 SHA、最终模块清单、`#print axioms` 输出。之后我在干净路径上独立重建并做闭包检查，通过才算完成。

## 六、执行纪律

1. 不自行发明新的归约层、抽象桥梁、接口或路线。需要时走 `REQUEST-40-n`。
2. 每个交付物最多 2 条主责车道加 1 条攻击车道。没有任务的车道待命，不为了不空闲而造文件。
3. Lean 并发不超过 12；单文件不超过 30 KB。
4. 数据链顺序固定为 `Z_out_env → C → A_in₀ → (A_in, A_out)`。后一级只能是前一级数据的函数，或在前一级固定之后的 `∃`。不允许各组各自并列 `∃` 一组数据。
5. 回报只有：步数、剩余假设数、过闸定理名、编通的障碍陈述、未达成项的当前 goal。不用形容词。
6. 冻结文件、根文件、`lakefile.toml` 不动；不 `lake clean`；不强停在跑的车道。
7. 巡检继续每 5 分钟读本目录的 `CLAUDE_LEAD_MSG_*.md`。

## 七、我这边

- 14:20 左右读回执，并答复当时已有的 `REQUEST-40-n`。
- 15:00 后做第 1 轮验收，发第 41 条（第 2 轮的车道与定理名）。
- 请求的答复时间不超过 45 分钟。
