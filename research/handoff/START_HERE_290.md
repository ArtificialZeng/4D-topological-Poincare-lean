# 四维拓扑庞加莱 Lean 形式化：给 Claude 的交接

这是截至 2026-10-16 的部分形式化成果。**完整原题尚未形式化完成，未提交网站，未运行 Comparator/Nanoda。** 四维拓扑庞加莱是 Freedman 已证明的数学定理；此任务是把已知证明形式化，不能把数学定理描述成未解决问题。

## 原始目标

课题：https://www.math-challenge.org/en/projects/poincare_4d_topological

参考仓库：https://github.com/qinz1yang/differential-geometry 与 https://github.com/frenzymath/PoincareConjecture

精确目标如下；这里只展示目标类型，并非声称该声明已经完成：

```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

不得新增光滑性、CW、去点可缩性或识别定理假设，不得新增未证明公理或将待证结论放进结构字段。最终应检查实际声明的完整类型及传递公理依赖。原始题目在 `analysis/official-benchmark-3f3786f/`；其中的 `sorry` 是基准占位符，不属于已验证证明。

## 交付与验证范围

| 部分 | 内容 | 当前验证 |
|---|---|---|
| 统一主工程 | `stable435/formal/`，290 个本地模块及 41 个 PoincareLib 参考模块 | 官方 Lean 4.35.0 统一构建通过；5087 次指定声明公理查询通过 |
| 增量 A | `research/finite_kink_children_kills/`，1 源、5 项公开声明 | 作者与独立审核均完整源码编译通过；语义审阅通过；尚未合并主工程 |
| 增量 B | `research/finite_pinched_nullity/`，5 源、62 项公开声明 | 作者与独立审核均完整源码编译通过；语义审阅通过；尚未合并主工程 |
| 未完分支 | `research/finite_kink_attachment_atlas/` | 工作草稿，`FiniteParentCommon.lean` 尚未编译通过，不计入已验证数量 |

主工程的 5087 次查询以及两个增量的 67 项查询仅观察到 `propext`、`Classical.choice`、`Quot.sound`。两个增量的全部公开声明都已查询；主工程数字是实际指定查询次数，不等于声称已枚举全工程所有公开声明。主构建有 739 条警告（733 条模块迁移建议、6 条弃用名称警告）；公理审计无警告。

主证据：`research/build435stable/main-verification.json`、`main-build.log`、`main-axioms.log`、`AxiomAudit.lean`。增量证据位于各目录的 `evidence/`；独立报告位于对应的 `*_peer_review/REPORT.md`，独立编译记录在其 `evidence/verification.json`。

增量 B 的作者 README 保留了写作当时的“待独立复核”历史状态；此包已附后来完成的独立 PASS 报告。以独立报告、当前交接清单及源码哈希为准。

工具链：Lean **4.35.0**，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`；Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。这是既有真实构建的记录；打包时复核文件哈希与压缩完整性，没有声称又在另一台机器完成一次全量构建。

## 已完成的重要证明

以下模块路径相对于 `stable435/formal/Poincare4D/`，除非另作说明。

- `PunctureContractibility.lean`：在原题精确假设下证明任意去点空间可缩。此步已经完成，不要重新添加 CW/ANR 或可缩性假设。
- 实际单次附着、有限及无限线性塔的商拓扑、图册、边界及相应连通性。线性塔结果不能直接替代一般 Casson 柄相对标准性。
- 任意有限 kink 数（包含零）的实际端口、商空间、H4 图册、物理边界、核心、完整双点纤维、强变形回缩与区间商同伦型。
- `FiniteGeneratorTubes`、`FiniteTubeBoundaryInterior`、`FiniteTubeGeneratorHomotopy`：任意有限族实际互不相交的边界管、完整边界对应以及中心圈到指定正向核心圈的同伦。
- `FinitePinchedRecursion`、`FinitePinchedGenerators`、`FinitePositiveGenerators`：实际 van Kampen 递归、自由群同构及带正确基点连接路径的正向生成元。端点 `freeGroupEquivActual` 的源是 `FreeGroup (Fin n)`，目标是实际父块的基本群。
- `FiniteOuterCoordinates`、`FiniteKinkMarkedAttachment`、`FiniteKinkChildrenAttachment`：各子块可有独立 kink 数和符号的实际有限附着；紧致性、Hausdorff 性、闭嵌入、保护区域和真实子核心圆盘填充。
- 增量 A：`FiniteKinkActualChildren.parent_fundamentalGroup_hom_eq_one`，整个父块诱导的基本群同态为零。
- 增量 B：`FiniteKinkActualChildren.parentInclusion_nullhomotopic`，整个实际父块包含映射零伦。证明逐条收缩核心圈，保留完整桥段与两端尾部，验证商空间上的联合连续性，并通过实际可缩实区间像完成收缩；并非仅凭基本群映射为零推断。

两个新增批次均依赖现有主工程。增量 B 的源码编译顺序为 `FiniteIntervalCollapse`、`CollapsedIntervalQuotient`、`FiniteLoopMotion`、`FinitePinchedNullity`、`FiniteKinkChildrenNullhomotopy`。保留冻结证明体，仅调整导入即可尝试主工程集成，随后必须重新跑统一构建及公理审计。不要将原研究短名模块与同内容的主工程模块同时导入。

## 仍缺少的核心形式化

`research/final_recognition_audit/REPORT.md` 是更早阶段的原文依赖审计。其部分有限几何建议已经完成，但下列实质义务仍未解决：

- 一般有限分支附着的完整实际图册、边界及后续无限构造；当前未完分支有具体尝试和失败记录。
- preferred zero framing，以及与两倍带符号 kink 数的比较。现有乘积管不自动提供这一标架结论。
- 原题流形中实际的 Whitney/Casson 插入、球面对偶与补空间基本群控制。
- 受控 design、压缩及保持附着标记的 Casson 柄标准性，或同样充分的完整替代路线。
- 最终从原题假设得到去点空间与 ℝ⁴ 的同胚，接上紧化得到目标球面同胚。

可缩性、图册、自由基本群和抽象附着内部零伦均不足以推出最终识别。高维参考证明的双余维条件也不能直接降到四维。不能用辅助模块数或编译成功代替目标定理的完成。

未完图册分支的两份局部文件有编译记录，但第三份草稿失败，且整个分支未经完整独立核验。详见其 `HANDOFF.md`。该目录只供接续思路使用。

## 依赖、来源与复现

`stable435/differential-geometry/` 包含实际需要的 512 个参考证明源码及隔离的 4.35 兼容适配；上游固定 `fd2f07fba4c6c102ba626c59153ad98da8f0d442`。包内 `DifferentialGeometry.lean` 是为依赖子集生成的聚合入口，不代表全上游仓库已验证。

41 个 PoincareLib 文件来自 `frenzymath/PoincareConjecture@62db01af9388dc1d9b56b66d6674f4c09b2318a2`。许可证、来源与冻结记录在 `stable435/formal/third_party/PoincareLib/`。

本包包含源码、锁定配置、验证日志及交接资料；不含 `.git`、账户配置、Lean 二进制、Mathlib 下载目录、编译缓存或 Freedman 全文 PDF。外部依赖需联网获取。

保留相对目录结构，安装 Python **3.9 或更新版**、Git 和 elan，然后在解压后的项目根目录运行：

```sh
python3 tools/verify_bundle.py
elan toolchain install leanprover/lean4:v4.35.0
cd stable435/formal
lake exe cache get
cd ../..
python3 tools/verify_bundle.py --build
```

不要随意升级 manifests 中的固定依赖。若缓存服务异常，原环境曾用官方回退 `MATHLIB_CACHE_DEBUG_USE_LEGACY=1 lake exe cache get`。

默认校验检查包内哈希、主构建记录及两个增量的作者和独立冻结记录。`--build` 重新编译 **290/41 主工程并运行 5087 次公理查询**；不会自动合并或编译额外 6 源。增量原验证脚本保留原机器工具链路径，移机运行需要调整。`research/build435stable/verify-current.py` 同样是原工作区历史脚本；移机先使用 `tools/verify_bundle.py`，不要直接运行依赖原 `.git` 与本机路径的历史脚本。

网站基准使用的固定 Lean/Mathlib 环境与本次 4.35 环境不同，详见 `analysis/challenge-requirements.md`。尚未完成网站所需最终验证和提交。

## Claude 接手建议

先核验哈希、目标类型和主构建证据，复现主工程；再检查两个新增批次的独立报告，将 6 源仅调整导入后集成，并重新运行统一构建与公理审计。随后从未完图册分支继续，处理真实几何、标架及 Freedman 识别义务。以精确目标声明存在并获内核验证为完成标准。

`STATUS.md`、`checkpoint.md` 及其他研究报告保留历史状态，有些提及未打包的原路径或旧阶段。当前交付范围以本说明、`HANDOFF_MANIFEST.json`、源码及实际证据为准。
