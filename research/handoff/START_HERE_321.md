# 四维拓扑庞加莱 Lean 形式化：当前源码与 Claude 接手说明

**完整原题的 Lean 形式化尚未完成，尚未提交网站，未运行 Comparator/Nanoda。** 四维拓扑庞加莱是 Freedman 已证明的数学定理；本任务是形式化其证明。此包交付截至打包时已经完成的辅助结果和最新未集成源码，不应作为原题已解决的提交。

这是 2026-10-16 的 **321 模块主工程 + 7 份未集成增量**。主工程源码与保存的成功编译记录逐文件哈希一致。打包验证文件完整性；没有声称在新机器上完成全量重编译。请先阅读本文件，再读 `HANDOFF_MANIFEST.json`。旧 `checkpoint.md`、研究报告及早期 HANDOFF 保留历史状态；与本说明冲突时，以本说明和对应最新验证记录为准。

## 精确原题

- 题目：https://www.math-challenge.org/en/projects/poincare_4d_topological
- 参考：https://github.com/qinz1yang/differential-geometry
- 参考：https://github.com/frenzymath/PoincareConjecture

以下是待完成的类型，**不是已证明的源码**：

```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

不得添加光滑性、CW、去点可缩性、识别定理等新假设，不得引入未证明公理或将待证几何结论作为结构字段。`analysis/official-benchmark-3f3786f/` 是原基准，其中 `sorry` 是原题占位符，不属于已验证成果。

## 交付与检查范围

| 部分 | 位置 | 实际状态 |
|---|---|---|
| 321 个本地模块 + 41 个 PoincareLib 模块 | `stable435/formal/` | 官方 Lean 4.35.0 构建成功，4801 jobs；5613 次指定声明的传递公理查询通过 |
| 孩子侧附着同伦，2 源 / 32 项公开声明 | `research/finite_child_trace_homotopy/` | 作者与独立复核均完整源码编译、公理检查通过；尚未集成 |
| 父侧附着同伦，1 源 / 17 项公开声明 | `research/finite_parent_trace_homotopy/` | 作者完整源码编译、公理检查通过；独立复核待做，尚未集成 |
| 无限分支塔，4 源 / 62 项公开声明 | `research/infinite_branching_tower/` | 作者完整源码编译、公理检查通过；独立复核待做，尚未集成 |

主工程与 7 份增量的上述查询只观察到 `propext`、`Classical.choice`、`Quot.sound`。主工程 5613 是实际指定查询次数，不等于枚举了全部历史公开声明。主构建有 740 条模块迁移提示及 6 条弃用提示，无错误；公理查询无警告。

主证据：`research/build435stable/main-verification.json`、`main-build.log`、`main-axioms.log`、`AxiomAudit.lean`。增量证据：各目录 `evidence/verification.json`、源码冻结清单及编译日志。孩子侧独立复核：`research/finite_child_trace_homotopy_peer_review/REPORT.md` 和 `evidence/verification.json`。

## 已有结果及接续位置

主模块默认位于 `stable435/formal/Poincare4D/`：

- `PunctureContractibility.lean`：在原题精确假设下，任意去点空间可缩；该步已完成，不要重新添加 CW/ANR 或可缩性假设。
- 任意有限 kink 数（包括零）的真实 self-plumbing 商空间、端口、核心、强变形回缩、图册、物理边界、外 collar、互不相交的生成元管及正向基点生成元。真实基本群对应 `FreeGroup (Fin n)`。
- 有限子块附着、实际子核心圆盘填充、整个单父块包含映射零伦，以及实际附着的道路连通性、图册和边界比较。单父块零伦不能直接当作任意整个分支阶段的零伦。
- 映射柱吸收、普通附着与双映射柱比较，以及实际父块到区间商模型的替换。
- `BranchingData`、`BranchingTower`、`FrontierOpen`、`BranchingModel`、`BranchingBoundary`、`BranchingAtlas`：真实递归有限分支阶段，紧致与 Hausdorff 性、闭嵌入、完整下一附着迹避开旧阶段、前沿之外开嵌入、完整 H4 图册、物理边界与 Mathlib 边界比较。树的数据仅编码层宽、kink 数、符号、子节点索引等组合数据，没有把图册或识别结论藏入字段。
- `JointRetracing`、`ParametricAdjunction`、`HomotopicParentAttachment`：真实联合回折收缩与商空间下降，附着映射同伦给出 Span 同伦等价，原孩子空间与整个父空间固定；不是整个映射柱内部固定。
- `ParentSDRAttachment`、`SpanParentHomeomorph`、`ParentSDRReplacement`、`FiniteKinkParentReplacement`：利用真实 SDR 与父空间同胚得到 `nextEquiv`，把实际有限 `Next` 变为 `PinchedModel`。孩子端公式包含真实 collar absorption，不能改写成未吸收的 collar 逐点恒等。

最后上述 13 个主模块已在旧 308 模块基础上通过作者、独立复核和统一编译后集成。旧包中的 `JointRetracing` 失败草稿状态已经过时；当前 canonical 版本已通过。

### 新增孩子端 2 源

`FiniteChildTraceHomotopy.traceHomotopy` 将整个实际 Σ 附着迹同伦到 `componentConstants`：每个孩子分量取该孩子的实际核心圆盘基点，始终保留孩子索引。Σ 孩子空间可能不连通，不能替换为一个全局常值。

`HomotopicChildAttachment.traceSpanEquiv childSign f` 用真实翻转同胚及已集成父端同伦等价处理孩子侧；正反向孩子/父空间精确公式齐全。2 源已独立复核，但尚未进入主工程。

### 新增父端 1 源

`FiniteParentTraceHomotopy.traceHomotopy sign count` 将 `pinchedMark` 同伦到 `canonicalMark count`。路线是完整法向圆盘收缩、实际中心圈到正向 canonical 圈的同伦、再投影到 PinchedInterval；证明了整个 Σ 上的联合连续性。`canonicalMark_interval` 保留正向实际商参数。`normalizedEquiv` 给出父侧正规化。

需要独立复核后再集成。一个可接的下一步是把该父侧等价与上面的孩子侧 `traceSpanEquiv` 组合，然后接 `FiniteKinkParentReplacement.nextEquiv`。这一步**尚未写成新源码**。进一步消去附着迹法向圆盘参数、得到圆圈附着模型也尚未实现，不能视作完成。

### 新增无限分支塔 4 源

`InfiniteBranchingTower.lean`、`InfiniteBranchingFinalTopology.lean`、`InfiniteBranchingBoundary.lean`、`InfiniteBranchingInterior.lean` 构造实际极限商拓扑、全阶段闭嵌入与覆盖、紧集包含于某完整阶段、最终拓扑、原始根附着标记、真实边界和内部图册、相应可数性。

`OpenStage n` 删除的是下一次**完整附着迹**，不是删除整个阶段边界；原始根附着管保留。全阶段在极限中的边界原像是 `keptStage`，不是整个旧边界。叶节点和空前沿也已处理。详见 `SPACE_AUDIT.md`。

4 源作者检查通过，尚未独立复核或集成。`NEXT_API_AUDIT.md` 是只读接续分析：紧圈落入有限阶段已有接口，但整个一般分支阶段的圈消灭/阶段零伦还缺证明，不能用单父块结果代替；更没有证明 Casson 柄相对标准性或 preferred framing。

## 原题仍缺什么

阅读 `research/final_recognition_audit/REPORT.md`，但注意其两 kink、一般有限分支几何等早期建议现在已有进展。核心未完成义务仍包括：

- preferred zero framing 与两倍带符号 kink 数的比较；乘积管不自动给出 preferred framing。
- 原题实际流形中的 Whitney/Casson 插入、球面对偶、补空间基本群控制。
- 受控 design、压缩和保留附着标记的 Casson 柄标准性，或另一条足够强且完整证明的几何路线。
- 原题去点空间与 ℝ⁴ 的同胚及最终球面同胚。若选择 proper h-cobordism 路线，还需真实 smoothing、proper homotopy 和 product 定理。

可缩性、基本群计算和抽象附着内部的零伦不足以推出最终识别；一般分支图册和紧集控制也不足够。参考高维证明的双余维条件要求 n≥5，不能只改维数常量降到 4。以上模块数量不是完成比例。

## 固定依赖与复现

Lean **4.35.0**，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`；Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

`stable435/differential-geometry/` 是当前依赖的 512 份参考证明源码及隔离兼容适配，固定上游 `fd2f07fba4c6c102ba626c59153ad98da8f0d442`。它不是完整上游仓库，也不代表完整上游已验证。聚合入口 `DifferentialGeometry.lean` 为打包生成，证明正文未改。41 份 PoincareLib 源码来自 `frenzymath/PoincareConjecture@62db01af9388dc1d9b56b66d6674f4c09b2318a2`，来源与许可在 `stable435/formal/third_party/PoincareLib/`。

包内含源码、固定依赖清单、编译和公理日志、近期原始源码与复核证据。为适合上传，不包含 `.git`、账户配置、Lean 二进制、Mathlib 下载目录、编译缓存或 Freedman 全文 PDF；依赖需联网取得。

安装 Python 3.9+、Git、elan，保持目录结构，在解压根目录执行：

```sh
python3 tools/verify_bundle.py
elan toolchain install leanprover/lean4:v4.35.0
cd stable435/formal
lake exe cache get
cd ../..
python3 tools/verify_bundle.py --build
```

默认只检查包内哈希、主构建证据和 7 份增量的已保存证据。`--build` 重编译 **321/41 主工程并运行 5613 次公理查询**，不会自动合并 7 份增量。增量原验证脚本含原机路径，移机需适配；其 `.lean` 源码导入关系与冻结清单已完整保留。不要任意更新固定依赖。原环境缓存服务异常时曾使用 `MATHLIB_CACHE_DEBUG_USE_LEGACY=1 lake exe cache get`。

网站环境与本地 4.35 环境不同，详见 `analysis/challenge-requirements.md`。建议 Claude 先复现主工程，再独立复核剩余两个批次、决定集成，最后针对上述真实几何缺口继续；不要把本包作为已完成原题上传。
