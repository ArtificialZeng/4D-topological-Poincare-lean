# 4维拓扑庞加莱题目与提交要求核验

核验日期：2026-10-16（Asia/Shanghai）。仅做公开资料读取与本地环境核验，未发起提交或外部消息。

## 核验结论

目标是 Freedman 的4维**拓扑**庞加莱定理，不是尚未解决的4维**光滑**庞加莱猜想。给定任意 Hausdorff 拓扑4维流形及其到标准4球面的同伦等价，须构造同胚的存在性证明。调用未证明的 Freedman 公理、给结果加上额外假设、用 `sorry`，均不满足此题的完整提交要求。

官方当前题页：[Lean Eval 题页](https://lean-lang.org/eval/problems/poincare_4d_topological/)。本次可访问的公开状态数据：[poincare_4d_topological.json](https://lean-lang.org/eval/site-data/v2/problems/poincare_4d_topological.json)。数据更新时间为 `2026-10-14T17:42:52Z`，该记录为 `active`、`visible: true`、`statement_revision: 1`，属于冻结的 `v1` 集合，`solutions: []`。这只说明这份官方公开数据没有列出已接受解，不能推断全球不存在相关形式化项目。本地副本：`analysis/official-current-problem-state.json`。

## 冻结基准与精确目标

根据主代理提供的 Math Challenge 页面固定版本，读取了 Lean Eval commit [`3f3786f3b4d9a4b64a5859b3036aca190cd25613`](https://github.com/leanprover/lean-eval/tree/3f3786f3b4d9a4b64a5859b3036aca190cd25613)，提交时间 `2026-07-31T17:10:11Z`。下载证据位于 `analysis/official-benchmark-3f3786f/`。

[冻结 Challenge.lean](https://github.com/leanprover/lean-eval/blob/3f3786f3b4d9a4b64a5859b3036aca190cd25613/generated/poincare_4d_topological/Challenge.lean) 的目标为：

```lean
import Mathlib

open Metric (sphere)
open ContinuousMap

theorem poincare_4d_topological {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (_h : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  sorry
```

这是要求替换的目标占位符，不是解答。提交名须为 `Submission.poincare_4d_topological`，其签名由固定 `Solution.lean` 桥接到上述目标。

[冻结 lakefile.toml](https://github.com/leanprover/lean-eval/blob/3f3786f3b4d9a4b64a5859b3036aca190cd25613/generated/poincare_4d_topological/lakefile.toml) 和 [lean-toolchain](https://github.com/leanprover/lean-eval/blob/3f3786f3b4d9a4b64a5859b3036aca190cd25613/generated/poincare_4d_topological/lean-toolchain) 固定：

- Lean `v4.32.2`。
- mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`。
- `autoImplicit = false`。

本机 `/Users/zeng/Documents/ChatGPT/math/StrongMasonAudit/mathlib` 的 Git HEAD 已核验恰为该 mathlib SHA，并有配套 Lean 4.32.2 二进制。

## 合格代码与验证要求

[冻结题目 README](https://github.com/leanprover/lean-eval/blob/3f3786f3b4d9a4b64a5859b3036aca190cd25613/generated/poincare_4d_topological/README.md) 规定：`Challenge.lean`、`Solution.lean` 是固定受信基准；证明写在 `Submission.lean` 和可选的 `Submission/` 本地模块。可用 Mathlib，其他辅助代码必须内联进提交工作区。

[冻结 config.json](https://github.com/leanprover/lean-eval/blob/3f3786f3b4d9a4b64a5859b3036aca190cd25613/generated/poincare_4d_topological/config.json) 只允许公理：

- `propext`
- `Quot.sound`
- `Classical.choice`

因而证明依赖中的 `sorryAx`、自设的 Freedman 公理或其他未许可公理会被拒绝。`#print axioms` 对人工审计有用，但不能取代完整 comparator 检查。

[冻结 SECURITY.md](https://github.com/leanprover/lean-eval/blob/3f3786f3b4d9a4b64a5859b3036aca190cd25613/SECURITY.md) 的验证策略检查精确目标及其传递依赖，并核验所有传递公理。`lake test` 运行 comparator。尽管 `config.json` 的 `enable_nanoda` 初值是 `false`，[固定 WorkspaceTest.lean](https://github.com/leanprover/lean-eval/blob/3f3786f3b4d9a4b64a5859b3036aca190cd25613/generated/poincare_4d_topological/WorkspaceTest.lean) 实际强制设成 `true`，要求 nanoda 独立内核再次验证。

冻结验证工具固定版本为：

| 工具 | 固定版本 |
|---|---|
| landrun | `5ed4a3db3a4ad930d577215c6b9abaa19df7f99f` |
| lean4export | `4e7915201d3f9f04470d9eae002fa695f7cdc589` |
| comparator | `71b52ec29e06d4b7d882726553b1ceb99a2499e0` |
| nanoda | `68d5ca9db226849b41a6fff59d796ff19d0a8840` |

landrun 是 Linux Landlock 沙箱，故本机 macOS 上的普通 Lean 编译和公理检查不能声称已通过此正式完整流水线。尚未运行 comparator/nanoda。

## 提交入口的时间差

冻结的2026-07-31基准 README 当时指向 [lean-eval-submissions](https://github.com/leanprover/lean-eval-submissions) 的 GitHub issue intake。当前官方 README 已指向稳定入口 [lean-lang.org/eval/submit/](https://lean-lang.org/eval/submit/) 和认证提交服务。该入口规则后来发生过变化，不能把冻结 README 的旧 issue 方式当作2026-10-16唯一当前通道。用户要求的 Math Challenge 页面入口由主代理在其登录浏览器中核实；本子任务未操作该浏览器页面，也未尝试提交。

## 已有基础与缺口

[固定版本 Mathlib 的 PoincareConjecture.lean](https://github.com/leanprover-community/mathlib4/blob/905b95818eb32af7874a58b427f50c1711a5e96c/Mathlib/Geometry/Manifold/PoincareConjecture.lean) 仅给出广义猜想的 `proof_wanted`，不是已证明结果。已有同伦等价、同胚、欧氏空间、球面和 `ChartedSpace` 基础。

实际用冻结环境编译审计探针：导入该 Mathlib 模块后检查 `ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere`，Lean 返回 `Unknown constant`（预期失败）。本地证据为 `analysis/ProofWantedCheck.expected-failure.lean` 与对应 `.log`；不要把这份审计探针放进应成功的构建目标。此版本的 Batteries 将 wanted 声明记录为空构造器的 `ProofWanted` 私有占位定义，其负载并无证明。

对该固定 Mathlib 的 `.lean` 源码检索 Casson、Freedman、Kirby–Siebenmann、h-cobordism、disk/disc embedding，命中仅为庞加莱文件里的历史注释。结合官方题目说明，可确定本库没有可直接调用的 Casson handle 定理或 Freedman 核心结果。完整完成须建立相关4维拓扑基础和深层证明，或先找到经过同等公理审计、能内联的外部完整实现；仅把5维定理改成4维或借助3维 Ricci flow 结果不能补足这一步。

数学主来源为 Freedman, *The topology of four-dimensional manifolds*, JDG 17 (1982), 357–453，[DOI](https://doi.org/10.4310/jdg/1214437136)，[原文扫描](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf)。其中 Theorem 1.6 是此拓扑4维目标；Theorem 1.1 是 Casson handle 的拓扑标准性。本文的证明材料是长期形式化所需的数学输入，不能作为 Lean 的公理替代品。
