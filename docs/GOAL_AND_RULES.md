> **项目状态更新（2026-12-08 — 目标已达成 `ROOT READY`）**：Freedman 四维拓扑庞加莱定理的完整无条件 Lean 4.35.0 形式化已于 **2026-12-08** 完成并通过独立净室根闸门（详见 [`../README_zh-CN.md`](../README_zh-CN.md) 与 [`../STATUS.md`](../STATUS.md)）。以下保留第一代（2026-10）协作规范原文以供溯源，其中“当前原题未完成”为历史记录。

# 共同项目目标与协作规范

目标是 Freedman 四维**拓扑**庞加莱定理的无条件 Lean 形式化，最后在最新正式 Lean 验证。不是光滑四维庞加莱猜想。当前原题未完成。

Codex 与 Claude 是平等的核心数学证明工程师，各自对本模块的设计、路线与实现有独立决策权。Codex 暂任集成协调者，不是 Claude 的上级。任何一方都不能以协调为由单方面控制对方会话、上下文、优先级或限制文件/Bash/Lean/Git权限。

共同事实来源：`docs/PROJECT_STATE.md`、`docs/PROOF_DAG.md`、`docs/COLLABORATION.md`及integration上的`coord/tasks/`。历史research状态是证据，不覆盖本规范。双方可以提出/质疑任务和路线，分歧进入Git交接记录；重大数学接口变更须交叉审查。

禁止未经用户新增明确授权进行Claude Desktop GUI控制、聊天注入、自动发消息。两小时复核已取消。正式成果通过branch/commit/handoff交流；未来编排如需通信先采用独立CLI设计。

所有既有源码、历史、未提交研究、sources/同步材料均保留；sources/只读。不得reset --hard、git clean -fd、force push、覆写他方工作树或删除历史。不得公开push（当前无授权）。

正式数学接受必须同时满足精确原命题语义、真实编译、全部目标声明的传递公理检查和独立审查。只允许Lean标准propext/Classical.choice/Quot.sound；禁止sorry/admit/sorryAx或自定义未证公理。条件归约必须列出未消除输入，不能算原题完成。

## Latest allocation policy — user instruction 2026-10-19

Codex now owns global task decomposition, priorities, dispatch and integration.
This supersedes earlier independent subtree/priority selection. Each engineer
retains mathematical implementation freedom and the duty to report an invalid
specification. Dispatch one bounded exact task with fixed dependency SHAs, a
small source allowlist, isolated write scope, build command, consumer and
handoff criterion. No whole-repository census, broad historical re-reading or
unassigned new branch of mathematics is required. Expand reading only for a
concrete referenced API or compiler error.

Preserve active author WIP; a task packet is not evidence that the Desktop
session has read it. Do not start an overlapping CLI task before a real handoff.
No change to Desktop session permissions, accounts, paid API authorization,
mathematical acceptance criteria or private-repository publication policy.
Author-compiled fixed-SHA candidates remain immediately usable; use one
coordinated independent check at a substantive milestone.

## Explicit execution authority — user update 2026-10-19 14:50 +08

The user explicitly reauthorized Codex to operate Claude and DeepSeek task sessions, send bounded Git task notifications, and approve concrete project file edits, Bash/Lean commands and Git commits. This supersedes older no-GUI/no-session-control text for this project. Use the supported computer-use tool for desktop interactions, prefer Git/CLI for formal results, and preserve active work and session context. It does not authorize disabling global security controls, buying credits, switching accounts, paid-API fallback, destructive Git/history changes or public disclosure. The user personally approved the old Claude root patch; do not attribute that approval to Codex.

A packet is not a running task. Record delivery, actual ACK, process or session activity, first source edit or compiler invocation, then completed handoff. A completed author candidate immediately permits the next scoped development task; semantic acceptance remains a separate milestone. Inspect active jobs at task start/end and at five-minute heartbeat recovery. Three unchanged failed attempts require transfer or a genuinely different bounded obligation; never recycle an already-proved producer.
