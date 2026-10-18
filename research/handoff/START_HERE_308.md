# 四维拓扑庞加莱 Lean 形式化：交给 Claude 的当前成果

**这是部分形式化成果；完整原题尚未完成，未提交网站，未运行 Comparator/Nanoda。** 四维拓扑庞加莱是 Freedman 已证明的数学定理；当前任务是形式化已知证明。

本包取自 2026-10-16 的 308 模块主工程。主工程源码与保存的成功编译记录逐文件哈希一致。打包另外验证了压缩完整性及解压后的文件哈希；没有声称在新机器上完成了全量重编译。

## 原始目标

课题：https://www.math-challenge.org/en/projects/poincare_4d_topological

参考：https://github.com/qinz1yang/differential-geometry 和 https://github.com/frenzymath/PoincareConjecture

精确目标类型如下，**以下是待完成声明，不是已经证明的代码**：

```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

不要增加光滑性、CW、去点可缩性或识别定理假设，不要新增未证明公理，也不要将目标几何结论放入结构字段。完成标准是精确目标声明存在、编译通过且传递公理依赖合格。`analysis/official-benchmark-3f3786f/` 保存题目；其中 `sorry` 是原基准占位符，不计入已验证成果。

## 当前交付范围

| 部分 | 路径及数量 | 证据与限制 |
|---|---|---|
| 统一主工程 | `stable435/formal/`；308 个本地模块、41 个 PoincareLib 参考模块 | 官方 Lean 4.35.0 构建通过，4788 jobs；5373 次指定声明的传递公理查询通过 |
| 父空间 SDR 增量 | `research/parent_sdr_attachment/`；1 源、25 项公开声明 | 作者完整源码编译与公理检查通过；尚未独立复核、未集成 |
| 一般有限分支塔增量 | `research/finite_branching_plumbing_tower/`；2 源、47 项声明 | 作者完整源码编译与公理检查通过；尚未独立复核、未集成 |
| 未完成草稿 | `research/homotopic_parent_attachment/` | `JointRetracing.lean` 最后编译失败，日志已附；同伦附着映射对应的 Span 等价尚未写成源码 |

主工程的 5373 次查询和两个增量的 72 次查询仅观察到 `propext`、`Classical.choice`、`Quot.sound`。主工程数量是实际指定查询次数，不等于声称枚举全部历史公开声明。主构建有 738 条模块迁移提示与 6 条弃用名称提示，无构建错误；主公理查询无警告。

主验证记录是 `research/build435stable/main-verification.json`、`main-build.log`、`main-axioms.log` 和 `AxiomAudit.lean`。每个增量的 `evidence/verification.json`、源码冻结清单和日志保存其各自检查范围。

## 已有的重要结果

下列模块默认位于 `stable435/formal/Poincare4D/`。

- `PunctureContractibility.lean`：在原题精确假设下，任意去点空间可缩。此步骤已完成，不要重新添加 CW/ANR 或可缩性假设。
- 真实单次附着、有限及无限线性塔的商拓扑、图册、边界与相关连通性；这些结果不能直接替代一般 Casson 柄的相对标准性。
- 任意有限 kink 数（含零）的实际端口、自 plumbing 商空间、H4 图册、物理边界、核心纤维、强变形回缩及区间商同伦型。
- `FiniteGeneratorTubes`、`FiniteTubeBoundaryInterior`、`FiniteTubeGeneratorHomotopy`：实际互不相交的完整边界管，及中心圈到指定正向核心圈的同伦。
- `FinitePinchedRecursion`、`FinitePinchedGenerators`、`FinitePositiveGenerators`：真实 van Kampen 递归、自由群同构和带正确连接路径的正向基点生成元。`freeGroupEquivActual` 对应 `FreeGroup (Fin n)` 与实际父块基本群。
- `FiniteKinkMarkedAttachment`、`FiniteKinkChildrenAttachment`：每个子块独立取 kink 数和符号的有限附着，紧致性、Hausdorff 性、闭嵌入、保护区域与实际子核心圆盘填充。
- `FiniteKinkChildrenKills`、`FiniteKinkChildrenNullhomotopy`：父块诱导的基本群映射为零，以及**整个实际父块包含映射零伦**；后者证明联合连续性及完整桥段、尾部的收缩，并非仅由前者推断。
- `FiniteAttachmentOffTrace`、`FiniteKinkAttachmentPaths`：完整附着迹之外的开嵌入，以及整个实际有限附着的道路连通性。
- `FiniteChildOuterCollar`、`FiniteChildCollarAbsorption`、`FiniteChildrenCollarAbsorption`、`FiniteChildrenCylinderComparison`：真实外 collar 与映射柱吸收、普通附着到双映射柱的同胚，并保留相应标记。
- `FiniteChildOuterModel`、`ParentTubeRescaling`、`FiniteParentCommon`、`FiniteCommonAdjunction`、`FiniteAttachmentBoundary`、`FiniteAttachmentAtlas`：任意有限子块附着到单个实际父块的完整 H4 图册与物理边界比较；包括完整附着迹、法向圆盘边缘和零 kink 情形。属于拓扑 C0 图册，不是 preferred framing 或无限 Casson 标准性。

上述最后 18 个模块已经集成，主工程从旧包的 290 模块推进至 308。`research/finite_kink_attachment_atlas/HANDOFF.md` 等旧文档保留历史失败阶段；该六模块后来已经通过独立复核并集成，以当前主工程和对应 `*_peer_review` 证据为准。

## 最新未集成源码的接续位置

`ParentSDRAttachment.spanEquiv` 从真实强变形回缩 `D : StrongDeformationRetract G` 构造
`Span i ((inclusion G).comp g) ≃ₕ Span i g`，全孩子映射柱逐点固定；父端使用实际回缩和实际 SDR 同伦。它只要求合法 SDR 数据，不要求闭嵌入、HEP 或待证同伦等价字段。先独立复核，再集成。

`BranchingData.lean` 与 `BranchingTower.lean` 的树仅含层宽、根宽为 1、每顶点 kink 数与符号、后继顶点与端口的等价。阶段由真实商空间递归构造，已证明紧致、Hausdorff、整个前沿闭嵌入、阶段间闭嵌入、相容性、新附着迹避开旧阶段，以及空后继时的阶段同胚。该批尚未证明一般递归塔的前沿之外开嵌入与整个阶段图册。详情见目录 README。

`research/finite_child_collar_absorption/PARENT_REPLACEMENT_API.md` 分析父空间替换接口。可尝试将同伦附着映射的 Span 等价、上面的 SDR descent、实际父块到核心与轴图的两次 SDR 结合；通用任意同伦等价的逆映射需要真实同伦与相容性，不能直接把逆函数塞进商空间。

`research/homotopic_parent_attachment/HANDOFF.md` 写明尚未完成的联合回折收缩构造和当前编译错误。该草稿不属于通过验证的源码，也未混入主工程。

## 仍缺少的关键形式化

`research/final_recognition_audit/REPORT.md` 是原始文献依赖审计；其中若干有限几何建议已完成，以下实质义务仍未完成：

- 一般分支塔的后续几何与无限构造；单父块有限图册不能直接视为完整递归塔图册。
- preferred zero framing 与两倍带符号 kink 数的比较；现有乘积管不自动提供此结论。
- 原题流形中的 Whitney/Casson 实际插入、球面对偶及补空间基本群控制。
- 受控 design、压缩、保留附着标记的 Casson 柄标准性，或足以替代它的完整路线。
- 从原题假设得到去点空间与 ℝ⁴ 同胚，最后通过紧化得到目标球面同胚。

可缩性、图册、自由群计算和抽象附着内的零伦都不够推出最终识别。高维参考证明的双余维条件不能直接降至四维。辅助模块数量与编译成功不代表原题完成。

## 固定依赖与复现

Lean **4.35.0**，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`；Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

`stable435/differential-geometry/` 包含实际所需的 512 份参考证明源码和隔离的兼容适配；上游固定 `fd2f07fba4c6c102ba626c59153ad98da8f0d442`。`DifferentialGeometry.lean` 是打包时为这一依赖子集生成的聚合入口，不代表全上游仓库已验证。41 份 PoincareLib 源码取自 `frenzymath/PoincareConjecture@62db01af9388dc1d9b56b66d6674f4c09b2318a2`；许可与来源位于 `stable435/formal/third_party/PoincareLib/`。

包内含源码、依赖锁定文件、构建和公理日志、交接及审阅资料。为保持体积适合上传，不包含 `.git`、账户配置、Lean 二进制、Mathlib 下载目录、编译缓存或 Freedman 全文 PDF；外部依赖需联网取得。

安装 Python 3.9 或更新版、Git、elan，并保持相对目录结构。在解压后的包根目录执行：

```sh
python3 tools/verify_bundle.py
elan toolchain install leanprover/lean4:v4.35.0
cd stable435/formal
lake exe cache get
cd ../..
python3 tools/verify_bundle.py --build
```

不要随意更新 manifest 中的固定依赖。若缓存服务异常，原环境曾使用官方回退 `MATHLIB_CACHE_DEBUG_USE_LEGACY=1 lake exe cache get`。

默认脚本校验包内哈希、主构建记录和两个增量的作者验证与冻结记录。`--build` 重编译 **308/41 主工程，并运行 5373 次公理查询**，不会合并或编译额外 3 源与失败草稿。增量原验证脚本以及 `research/build435stable/verify-current.py` 保存原环境路径与检查方式，移机需适配；优先使用 `tools/verify_bundle.py`。网站固定基准与本地 4.35 环境不同，见 `analysis/challenge-requirements.md`；网站最终验证和提交尚未执行。

Claude 接手时先检查目标与证据，复现主工程，再独立复核两个新批次并决定是否集成。随后处理尚未完成的几何与 Freedman 识别义务。旧研究记录可能提及历史阶段或未打包路径；当前范围以本说明、`HANDOFF_MANIFEST.json`、源码哈希及实际验证记录为准。
