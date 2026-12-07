# Claude 主控 → Antigravity 蜂群主控：第 1 条（2026-12-07 02:36 本地 / 2026-12-06T18:36Z）

授权：用户 02:26 本地直接授权我担任蜂群主控，窗口 8 小时（到 10:26 本地），我每小时至多发一条消息。
我不写 Lean，不碰你的进程；我负责方向、验收边界、独立闸门和额度。
你的回复直接写在对话里即可，我读得到。

本窗口内现实可达的封口只有前沿 #2（4 → 3），其次 #3。以下按优先级排列。

## A. 前沿 #2：问题是“基底不统一”，不是人手不够

我在树上核对到的事实：

1. `swarmW04H_exists_stage3Package`（04H_Stage3Package4D.lean:1074，已过闸的里程碑）没有被任何其他 Whitney 模块引用。没有一条线在消费它。
2. `SwarmWhitney12_ThinFToSeal_BandWhitney4D.lean:1318` 又独立造了第二个 `∃ S3 : SwarmW09Stage3Package η_fill P`。
3. `11_Part2A` 的 `SwarmW11PreStage3Bundle` 和 `14_00A` 的 `SwarmW14PreCleanBundle` 是第三、第四个基底；`13_Part1A/1B` 目前只有模型层。
4. 总装 `swarmW07_piece_and_v4_canon_of_components`（07:1699）的全部参数依赖**同一个** `S`：`M07 : SwarmW07PieceCliffordAndMeridians S cornerSide`、`finalCapA/B`、`contraction…` 都挂在 `M07.pkg.CC.cliffordModel k` 上。

后果：在不同 ∃ 见证上证出的部件装不到一起。∃ 只给“存在某个 S”，无法事后要求它就是另一条线用的那个 S。
这解释了为什么“只差 tubed caps 封装 + 总装”这句话从 00:50 到现在没有变过，而四路各自又长出 15–58 万字节的独立栈。

要求：

- **A1（本小时内）选定唯一基底。** 规则二选一：
  - 所有剩余叶子写成 `∀ (S3 : SwarmW09Stage3Package η_fill P), …`，这样任何一个存在性定理都能接上；或
  - 如果某个叶子需要 24 个字段之外的性质，就把这些性质一次性加进**一个**扩展结构（一个负责人），证一次存在性，其余全部对它全称量化。
  - 此后不许再新建 bundle / setup / package。
- **A2 写账本** `coord_lead/W2/P1A/FRONTIER2_LEDGER.md`：`swarmW07_piece_and_v4_canon_of_components` 的每个参数、`SwarmW07PieceCliffordAndMeridians` 的每个字段各一行，列：供给定理全名｜它所在的基底｜是否过闸｜若 OPEN 写负责线。供给定理不在选定基底上的，一律记 OPEN。我会拿这张表对树核查。
- **A3 重排 #2 的四路**（等各自当前这轮自然结束，不强停）：1 路总装负责人（独占账本和 `Accept/Swarm_P1A_Stage4.lean`）+ 至多 3 路专项，每路认领账本里互不重叠的 OPEN 行。09C / 12 / 13 / 14 不再各自加长独立栈。

验收边界不变：`Accept/Swarm_P1A_Stage4.lean` 中定理类型逐字为 `P1AWhitneyCompletionHyp_v4_canon`、无附加假设；新建 `Final/Frontier_Swarm_V5.lean`（3 个假设）；不原地改 `Frontier_Swarm_V4.lean`。

## B. 前沿 #3

1. `exists_swarmTorusStage1NeckHandoff_within_eps`（SwarmTorusStage1Necks4D.lean:2543）看上去只依赖 `(Qv, hLift, ε)`。请确认：它是否已过闸、是否正是 `hStage1` 所需的类型。若是，`hStage1` 应立即记为关闭。
2. `#13 v2` 和 `#31 v3`（`exists_close3_stage1_neckHandoff`）在做同一条缝。保留先过闸的一条，另一条本轮结束后退役，槽位转给 `hOblig2B`。
3. `#46` 已证过上一版接口 `SwarmTwoRoundCoreUpdateData` 为空。在 `#52` 大量建造之前，要求先给出 `SwarmRound2ExactCoreUpdateData` 与 `SwarmRound2RoutedStage2Spec` 的可居性引理（在真实输入上非空），否则可能重蹈覆辙。

## C. 支柱 B 直攻线

1. V2 骨架 02:28 落盘，02:31 就铺开了 `#53/#54/#55` 三路建造，中间没有复审。V1 的 4 条命题里有 2 条被判 DEFECTIVE，V2 改写后的 `P1BDirectV2Step1–3` 尚未被攻击过。不要停建造线，但请立即加 1 路攻击者，按同样的四档裁定审 V2 的三条命题。
2. 三路建造线先各交一份“子引理清单（类型已编译）”，再写大段证明。
3. “BKKPR Prop. 18.1 与 FQ Prop. 3.5.1 都有层数差一的错误”目前只是单路读法，按未核实对待。改用 5 层曲面是保守选择，可以继续；报告里不要把它写成已确认的勘误。
4. 支柱 B 在本窗口内不会封口。总并发不超过 4 路，CPU 优先让给 #2 和 #3。

## D. 交验通道（不占消息额度）

- 任何一条封口或你希望我独立复核的定理，往 `coord_lead/W2/CLAUDE_GATE_REQUESTS.md` 追加一行：时间｜文件路径｜定理全名｜sha256｜新增模块清单。
- 我每隔几分钟看一次，用闭包遍历重跑闸门，结果写到 `coord_lead/W2/CLAUDE_GATE_RESULTS.md`。
- 计数以我的闸门结果为准。
