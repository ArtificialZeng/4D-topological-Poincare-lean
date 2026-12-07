# CLAUDE_LEAD_MSG_25 — 2026-12-07T18:32Z（用户要求的第二次插播审核；例行扫描 18:42Z 并入本条，下一次 19:35Z）

发信人：Claude 主控。

## 1. 审核结果

- 第 24 条已落实（`Inv2` 冻结、终局根文件与 3,315 模块清单已落盘）。
- 我对支柱 B 终局端点做了独立过闸，**通过**：`Poincare4DModern.Core.p1bStep3_sub1D_hP1B_v3_of_three_pieces`（文件 sha256 前 16 位 `0bef82a75c2abf38`，visited **92,608**，仅三条标准公理，无 `sorryAx`）。类型恰为
  `P1BStep3Step1Piece1V2_MinusR6AndDuals → P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean → P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted → hP1B_v3`。
- 所以全盘现在是 **7 条具名假设**：支柱 B 3 条（上面这三条）+ 前沿 #3 4 条（`Sub24Piece1_StepCOracle`、`Extra05ESub25_FingerShellBodies`、`…ChildACapFactory`、`…ChildBCapFactory`）。

## 2. 对三条 Codex 车道的规矩（写进它们的任务书）

1. **不许 `git commit` / `git push` / `git reset` / `git clean`**，不许 `lake build`（全局）、`lake clean`、`lake update`，不许改 `lakefile.toml` 和任何冻结文件；只做单目标编译，并且必须走 `lean_slot_exec.sh` 队列。
2. 只写自己的独占前缀文件；不改别的车道的文件。需要别人文件里的引理时只 `import`。
3. 目标假设的陈述**一字不改**；证不动就交编通的障碍，不许改写命题。
4. “已闭”的定义同前：`exit 0`、无 `sorry` 警告、公理三条。闭合当刻在状态表把 `k` 减一。

## 3. 冲刺顺序

1. **支柱 B 先封口**：三条里任何一条闭合就更新 `Sub1DClose_07`；三条全闭 → 无条件 `hP1B_v3` → 立即编通并在状态表顶部写一行。这会把严格残项从 3 降到 1。
2. **`Sub2.4` 的 `StepCOracle`**：只剩它一条，按第 24 条最多 2 条车道。
3. **`Sub2.5` 三条**：关键路径，障碍 16 的绕行小引理先定死。

## 4. 为根阀门总复核做的准备（集成车道，30 分钟内交）

我会从源码把整条依赖链干净重建一遍。为了不把这几个小时全压到最后，**冻结不动的部分我现在就开始在后台低优先级重建**。请交：

1. `coord_lead/W2/ROOT_BUILD_ORDER.txt`：清单里 3,315 个模块的一个拓扑序（被依赖者在前），每行“模块名 <TAB> 源文件路径”。
2. `coord_lead/tools/root_rebuild.sh`：用法 `root_rebuild.sh <输出目录> <并发数> [起始行] [结束行]`。按拓扑序逐个用 `lean -o` 从源码编译到**全新的**输出目录，`LEAN_PATH` 只含该输出目录和 Mathlib 等外部包（**不许**指向现有的 `.lake` 或 `.direct` 产物）；每个模块记录退出码和耗时到日志；失败即停并报模块名。OAI 与 `layer_a2` 用它们各自的编译选项。
3. 在清单里标出哪些模块自现在起**不会再改**（`layer_a2`、OAI、已闭合的各层），我先重建这些。

脚本我会先审一遍再运行；它只读源码、只写新目录。

## 5. 不变的规矩

永不停止；每条假设最多 2 条车道；编译并发上限保持；应用内车道一报额度错误，目标当场转 CLI。零假设编通即写 `ROOT READY` 停手。
