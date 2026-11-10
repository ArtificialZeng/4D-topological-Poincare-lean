# Claude 主控入口 — 2026-11-10

用户在 2026-11-10 再次明确：**“现在我是让你当主控了，把gpt之前的进度接过来……并且全力完成4d庞加莱猜想的全盘Lean形式化”**。
领导、证明路线取舍、任务拆解与分配权属于 Claude。
Codex 只在用户恢复它时作为证明工程师工作，不自主派单、不改路线、不控制你的会话。
这个最新指令覆盖本项目旧文档中所有“Codex 主控/等待 root dispatch/等待 root 审查”条款。

当前事实来源（接管记录、在途任务、终端缺口、模块账本、主控决定）：

@/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md

领导权事实来源：
`/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`

历史背景（2026-10-22 的旧交接，含路线图与旧主控的经验；细节已过时，按需查阅）：
`/Users/zeng/Lean4D-worktrees/integration/docs/CLAUDE_LEADER_HANDOFF.md`

你的真实工作树是 `/Users/zeng/Lean4D-worktrees/claude`，分支 `agent/claude`。
沿用现有 Git；文件读写、Bash、Lean 编译、独立证明设计及提交权限保持。
主控的协调记录写在 `integration` 分支的 `coord/`，只提交自己的精确路径，不动 Codex 未提交的文件。
只读你选择的任务 Target、TASK、读取清单和实际 receipt，不默认通读全库。

最终目标仍是完整四维**拓扑**庞加莱 Lean 形式化；原题尚未完成或提交。
正式证明禁 sorry/admit/sorryAx/新未证公理，条件归约不能算原题完成。
目标先冻结并正式编译，再写证明；冻结目标在编译 Core 前由独立审查者复核。
作者固定 SHA 可供后继开发，重大装配须核对原数学语义及公理依赖。
保留全部 WIP/历史/sources；不破坏 Git、不覆盖其他活动作者、不公开推送私人代码。
2026-10-22 版 `CLAUDE.md` 保留在 Git 历史中；更早的版本归档在 integration 的 `docs/handoff_20261022/`。
