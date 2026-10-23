# 给 Claude 的有界评估请求

请评估 Freedman 四维拓扑庞加莱 Lean 工程是否应继续当前实现路线，以及下一段应关闭什么真实数学接口。

先读：
`/Users/zeng/Lean4D-worktrees/integration/docs/CLAUDE_CHECKPOINT_REVIEW_20261023.md`

这是现状 checkpoint，不要求重新扫全库，不预设 Codex 的路线正确。完整原题尚未形式化完成。旧“53%”与模型贡献比例不是可验证覆盖率，不能用作你估算的锚点。

按需读取同目录 checkpoint 中的 exact Targets、固定 SHA 和 evidence；优先审查：

1. 原完整盘族的目标曲线避让、movability/capture、hcross、混合 no_triples，能否真正接到已有 protected clearing，而不偷加成功输入。
2. 你已完成的 SAME whole-two-cell/Q 闭集拼接 `ff4e0a9b` 后，原始三柄/开邻域相对扩张/实际消去的最小下一消费者。
3. 任意无限 Casson 标准性和受控收缩是否仍缺独立的大段实质证明；明确已有有限层、补集和商结论不能覆盖的假设。

请输出：

- 你确认的已证结果，以及发现的具体断口（声明全名/文件/前提或原文定位）。
- 是否继续当前路线；哪些节点继续、暂缓或换规格，并说明证据。
- 至多三项下一阶段任务：精确输入→输出、已有供应者 SHA、真实消费者、完成判据、失败后转交条件。
- 哪些结论你只读了签名，哪些读了证明体，哪些实际编译过。未编译不能说编译通过；未知不能说数学开放。

这次评估不自动授权你覆写他方 worktree、改领导状态或启动重叠作者。保留所有 WIP。可以在自己的空闲、独占 review scope 写评估并提交，通过 Git handoff 回传；没有要求你在活跃证明中途停止。它也不是再次复核每一个基础引理的请求。
