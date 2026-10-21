# 原有限 whole framed 与 FullProduct：最小源码集成方案

此目录只做有界的 import / Git 来源准备。未编译、未改数学源码、未修改 Git/index，未声称已集成或已做全链验证。目标冻结为 `adad090dbf3356714f7e910651fefdab823f92a1` 与 `d3689ad25df8ecb85cb74b9d818c76d4b48a41e5`；Claude 后续 depth CP0/CP1/CP2/CP2a 不纳入本闭包。

从 actual_finite_framed_assembly 的固定 LEAN_PATH 出发，按实际先命中 object root 定位源码，递归解析 Lean imports；stable435 中的项目库 / DifferentialGeometry 作为冻结参考边界，不展开其内部图，也不重编。仅对 import 可达自有源码路径比较 Git blob，没有全库扫描或哈希普查。

## 闭包与来源

- 自有模块 209：Codex 98、Claude 106、DeepSeek 5。
- 初始集成检查点 `838839e6eb952c5469476318c3a495e4a85207b0` 缺源码 194 个，已有相同源码 15 个，同路径异内容 0 个；所有自有源码均与作者 committed HEAD 一致。
- 冻结项目库边界 37 个。直接 Mathlib imports 23 个全部最终指向 stable435 Mathlib bank（有些先命中 evidence bank 的符号链接）。不需要复制或重编这些冻结参考库。
- 106 条作者原提交：Codex 18、Claude 83、DeepSeek 5。Claude 83 包括原 Level / Whitehead 底层源码 12 条，因此不能只导入后面的约 60 条 psi 提交。
- `import_closure.json` 给出模块、实际 object root、源码路径、imports、源码最后作者提交和集成差异；`missing_modules.md` 列出缺失模块；`ordered_original_commits.md` 给出全部原提交顺序。

## 最小无冲突接缝

不追补外围文档整段旧历史。那会卷入数十条协调 / 收件箱提交和闭包外 Lean。只补齐五个文档的必要历史前像，保留全部 106 条作者原提交。

根代理已独立完成第一批 10 条，作者到集成提交映射保存在 integration 的 `coord/integration/actual-finite-framed-20261021/author-imports.json`。本方案后续固定基线为 `b7cddcde4484728193fa10e7f2a90cad9fc2c46c`。

1. 在该 integration 基线的四个缺失路径导入 `remaining_integration_plan.json` 中 `prelude_seed_missing_document_files` 指定的 exact source_commit:path。四个文件均不存在于该基线，不覆盖既有文件。以一个有来源说明的 integration 文档提交记录。
2. 按 `remaining_sequence` 依次 cherry-pick 剩余 96 个作者原提交。`remaining_original_commits.md` 是同一序列的纯 SHA 清单。
3. 在 `692c14caa9e8e9e04bf4f7667cba551eb6c847ac` 之前，按 `interleaved_build_records_bridge` 将 BUILD-RECORDS 补至作者 `8afb188a19aac5145a73e44422e5f24b8aa35a47` 的该单一路径版本，以第二个有来源说明的 integration 文档提交记录。这是严格前缀追加，1432 → 2868 bytes，已有内容完整保留。不要导入该作者提交中的闭包外 Lean。

四文件的来源提交、Git blob ID、BUILD 前后 blob 及严格前缀证据全部位于 `remaining_integration_plan.json`。只操作 integration；不修改任何 author worktree。执行者应继续使用根的统一 Git 锁，并在操作前确认相关路径没有新的工作区改动。

## 已验证的工程边界

`commit_path_simulation.json` 对原 106 条的 1387 个实际触及路径逐项模拟，唯一的 5 处前像断链都在上述非数学文档，数学源码 0 处。

`remaining_with_bridges_simulation.json` 在首批 10 条后的固定基线，纯内存模拟四文件前置 + BUILD 追加 + 剩余 96 条：全部 patch oldblob 严格匹配，前像冲突 0；最终 209 个自有源码 blob 全部与作者版本一致，差异 0。该结果只证明读取时的树状态和路径计划；不等于实际 cherry-pick 已成功，也不等于 Lean 编译或全链验证。

作者 environment.json 仍记载绝对路径与固定缓存 banks；应保留其来源，另建 integration 的装载 / 验证记录，不要改写作者证据让它看似在 integration 编译。源码接入完成后，可由根代理做窄范围装载验证并如实标明范围；本准备工作没有运行该验证。
