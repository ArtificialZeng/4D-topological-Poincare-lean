# AXLE：三方共享的可选 Lean 辅助工具

适用 Codex、Claude 与 DeepSeek；2026-10-19 已实际测试 AXLE 1.9.0 /
Lean 4.35.0。检查了 16 次证明服务请求，包含真实通用拓扑引理、错误证明、
`sorry`、自造公理、偷换陈述、状态提取、受限修复及自定义导入边界。
[实测报告](../research/git_codex/axle_evaluation_20261019/REPORT.md)与
[结果](../research/git_codex/axle_evaluation_20261019/RESULTS.json)保存原始证据。

## 何时用

- 调试只依赖 Mathlib 的独立引理，需要逐行目标状态时。
- 对照独立保存的原定理签名检查候选证明，防止多加假设。
- 尝试 `omega` 等短终结策略，或清除已闭合证明之后的多余策略。
- 做可复现的第二种诊断；不要在每个已成功的本地编译之后重复调用。

这是云服务：只提交明确选择的自包含片段，不上传整个私有仓库、日志、
凭据或依赖目录。尚未确认服务的代码留存政策。已有用户授权允许本项目
测试并采用有效工具；命令中的 `--send-to-axle` 表示工程师已选定本次
要发送的文件，不是要求用户逐次回复。

自定义模块不能直接在云端导入。本地已有模块的同一 consumer 在实测中
本地通过、云端缺模块。需要项目专用依赖时，继续用本地 Lean；不要为了
让 AXLE 通过而改定义、删除假设、加入公理或大规模展开私有依赖。

## 本机共享入口

共享脚本仅使用 Python 标准库；可直接使用本机隔离 Python：
`/Users/zeng/.cache/lean4d-tools/axle-1.9.0/bin/python`。
共享脚本：`/Users/zeng/Lean4D-worktrees/integration/tools/axle_assist.py`。
各 Worker 在自己的工作树运行，输出目录必须是自己的新目录。

```sh
/Users/zeng/.cache/lean4d-tools/axle-1.9.0/bin/python \
  /Users/zeng/Lean4D-worktrees/integration/tools/axle_assist.py \
  states /absolute/path/to/Standalone.lean \
  --out /absolute/path/to/own/new-axle-evidence --send-to-axle
```

将 `states` 换成 `check` 可检查片段。签名验证用：

```sh
/Users/zeng/.cache/lean4d-tools/axle-1.9.0/bin/python \
  /Users/zeng/Lean4D-worktrees/integration/tools/axle_assist.py \
  verify /absolute/path/to/Candidate.lean \
  --statement /absolute/path/to/OriginalStatement.lean \
  --out /absolute/path/to/own/new-verify-evidence --send-to-axle
```

受限修复用 `repair FILE --repair apply_terminal_tactics --terminal-tactic omega`，
加相同的 `--out` 和 `--send-to-axle`。默认不运行 AXLE 全部修复选项，
因为其默认包含 `insert_sorries`。工具不自动修改输入文件。

原声明必须独立保留，不能从候选证明的改弱签名反向生成。原声明中的
`sorry` 仅作为待证契约占位，不允许出现在正式接受的证明中。

## 固定规则

- 匿名、官方地址、Lean 4.35.0；不读取 API key、不切换账户、不启用计费。
- 单请求、显式超时、无无限重试；网络错误时回到本地流程。
  共享适配器不读取系统代理/认证配置；若某环境必须走代理而调用失败，
  保留失败记录并用本地 Lean，不修改账户或权限作为绕过。
- 单文件不超过 128 KiB，只允许工具声明支持的标准/Mathlib imports。
  不遍历工程寻找或上传依赖。
- `ignore_imports=False`，完整处理片段，不用 names/indices 跳过其他证明。
  可为独立片段显式选择 `import Mathlib` 使用服务端预加载环境；不要让
  服务静默替换原工程的 imports。
- `check` 的 `okay` 单独不足以验收：错误/失败声明也必须检查。
  `verify` 不允许额外公理、permitted_sorries 或其他验证豁免。
- AXLE 返回结果一律是辅助结果，不自动成为 L1/L2/L3，不更改任务状态。
  真实修改仍须在原项目精确依赖下本地编译、全声明公理审计及交叉审查。
- `states` 退出 0 仅表示取得诊断；仍须查看原始响应的错误和 `truncated`。
  适配器的互斥锁是进程内的，不是所有 Worker 的全局限流器；沿用每个
  Worker 一次一个任务的既有调度，不另外启动批量云请求循环。
- 不把同一 Lean 版本误称为同一 Mathlib revision；当前服务端未给出该
  revision。原始请求、响应、源码哈希和耗时留在自己任务的证据目录。

本次允许三方采用这一个共享入口，无需改动每个 Desktop/CLI 的权限、
会话或 MCP 配置。现有 worker 不被中断；下一次任务开始或交接时读取
本规范。有具体诊断需求才调用，不为“工具使用率”增加无用请求。
