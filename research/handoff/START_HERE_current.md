# 四维拓扑庞加莱 Lean 形式化：给 Claude 的交接

这是截至 2026-10-16 的**部分形式化成果**。完整原题定理尚未形式化完成，未提交网站，未运行 Comparator/Nanoda。四维拓扑庞加莱是 Freedman 已证明的数学定理；此任务是形式化已知证明。

## 原始目标

参考仓库：
- https://github.com/qinz1yang/differential-geometry
- https://github.com/frenzymath/PoincareConjecture

目标课题：https://www.math-challenge.org/en/projects/poincare_4d_topological

精确目标类型如下；这只是说明中的类型展示，不是已完成的声明：

```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

不得新增光滑性、CW、去点可缩性、识别定理等假设，不得加入未证明公理或把待证结论放进结构字段。最终必须检查实际声明类型及全部传递公理。官方原始题目/占位符存放在 `analysis/official-benchmark-3f3786f/`，其中的 `sorry` 是原始题目占位符，不属于本包已验证证明。

## 当前交付与验证范围

| 层次 | 内容 | 已完成验证 |
|---|---|---|
| 统一主工程 | `stable435/formal/`：267 个本地模块，41 个 PoincareLib 参考模块 | 官方 Lean 4.35.0 统一编译通过；4723 项公开声明的传递公理检查仅含 `propext`、`Classical.choice`、`Quot.sound` |
| 增量 A | `research/finite_kink_generator_tubes/`：7 源 /90 项 | 作者完整源码及公理检查通过；另有独立完整源码编译和公理检查通过；人工语义复核尚未全部完成，未集成主工程 |
| 增量 B | `research/finite_kink_tube_generators/`：4 源 /42 项 | 作者完整源码及公理检查通过；独立复核、主工程集成未做 |
| 增量 C | `research/two_kink_children_nullhomotopy/`：2 源 /3 项 | 作者完整源码及公理检查通过；独立复核、主工程集成未做 |
| 增量 D | `research/finite_kink_fundamental_group/`：4 源 /106 项 | 作者完整源码及公理检查通过；仅中间几何和代数，任意有限秩基本群最终端点尚未完成；独立复核、主工程集成未做 |

以上共 17 份未集成增量、241 项公开声明，**不能并入 267 模块统一构建的统计**。各研究目录附 `HANDOFF.md`、`source-freeze.json`、验证脚本、`evidence/verification.json`、完整日志和公理查询文件。冻结源码必须与记录哈希相符。

主工程证据位于 `research/build435stable/main-verification.json`、`main-build.log`、`main-axioms.log`。编译有 735 条警告（729 条模块迁移建议和 6 条弃用名称警告），公理审计无警告。

实际工具链是 Lean 4.35.0，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`；Mathlib 固定 `56a005855ea17e0b0958f73ec801ae140b0a1679`。这里记录既有真实编译结果；打包没有重新跑一次全部 Lean 构建，也没有在新机器上完成独立重建。

## 已完成成果中的关键位置

- `Poincare4D/PunctureContractibility.lean`：在原题精确假设下证明任意去点空间可缩。此步骤已完成，不要重新增加 CW/ANR 或可缩性假设。
- 实际单次附着、有限及无限线性塔的商拓扑、图册、边界和连通性。这些成果不等于一般 Casson 柄相对标准性。
- 两个独立 kink 的实际商空间、完整核心双纤维判据、整体强变形回缩、区间识别商同伦型、秩二自由基本群及明确生成回路。
- `TwoKinkChildrenAttachment` / `TwoKinkChildrenKills`：沿两条实际不交边界管附着子块，证明父块基本群映射为零。
- 任意有限 kink 数（含零）的实际几何：端口、商空间、H4 图册、物理边界、核心与完整双点纤维、核心强变形回缩和区间商同伦型。
- 增量 A/B：任意有限个实际不交边界乘积管、其真实边界内部以及管中心圈到指定核心圈的正向自由同伦。
- 增量 C：整个双 kink 父块包含映射的实际零伦，使用真正的两条子块填充；不是从基本群映射为零直接推断。
- 增量 D：有限区间商的饱和开覆盖、左右同伦型、自由群后继代数；尚待 van Kampen 递归、实际基点与生成元对应。

路径均相对于 `stable435/formal/` 或上述研究目录。详细符号见各文件和 HANDOFF。

## 仍缺少的核心证明

`research/final_recognition_audit/REPORT.md` 是较早阶段的原文依赖审计，末尾建议的部分有限几何现在已经完成；其所列**零标架、环境插入、受控标准性与最终识别义务仍未完成**。

需要继续证明一般有限分支及其实际附着生成元对应、preferred zero framing 与两倍带符号 kink 数的比较、在原题流形相关几何中的受控 Whitney/Casson 插入、design/压缩和带附着标记的 Casson 标准性，或提供同等充分的完整替代路线。最终要得到原题去点空间与 ℝ⁴ 的实际同胚，再接已有紧化步骤。

可缩性、图册、自由基本群及抽象塔内部零伦都不足以完成该识别。高维参考证明的双余维要求不能直接用于四维。不要将“辅助模块全部编译通过”写成“原题完成”。

## 依赖、来源与移机复现

`stable435/differential-geometry/` 收录实际需要的参考源码依赖闭包和隔离的 Lean 4.35 兼容适配；上游 commit 为 `fd2f07fba4c6c102ba626c59153ad98da8f0d442`。包内根聚合文件专为所附子集生成，不代表全库验证。

41 个 PoincareLib 参考文件来自 `frenzymath/PoincareConjecture@62db01af9388dc1d9b56b66d6674f4c09b2318a2`。许可证、来源、冻结记录在 `stable435/formal/third_party/PoincareLib/`。

本包不附 `.git`、账户配置、Lean 二进制、Mathlib 下载目录、编译缓存或 Freedman 全文 PDF。它包含证明源码、锁定版本、验证记录及交接材料，非离线工具链安装包。

保留整个相对目录结构，安装 Python 3、Git 和 elan 后：

```sh
python3 tools/verify_bundle.py
elan toolchain install leanprover/lean4:v4.35.0
cd stable435/formal
lake exe cache get
cd ../..
python3 tools/verify_bundle.py --build
```

不要随意升级 Lake manifests 的固定依赖。下载需联网；缓存服务异常时，原环境使用过官方回退 `MATHLIB_CACHE_DEBUG_USE_LEGACY=1 lake exe cache get`。

默认校验核对包内哈希、原主工程证据与增量冻结记录；`--build` 重新编译 **267/41 主工程及 4723 项公理检查**，不会自动验证或合并额外 17 源。额外源码的原验证脚本保留本机绝对工具链路径，移机时需调整；执行顺序与依赖见各 HANDOFF。增量 B 依赖增量 A，必须用同一套导入体系，避免同时导入内容相同的原研究命名空间和后续主工程迁移版本。

网站基准的固定 Lean/Mathlib 版本与本次 4.35 环境不同；详细原始要求在 `analysis/challenge-requirements.md`。本包既未运行网站验证，也未提交。

## 建议 Claude 接手顺序

先核验哈希和精确目标；复现主工程；独立审阅上述 17 个增量并复核完整源码/公理依赖，再仅迁移必要导入后合并主工程。随后推进任意有限基本群与实际生成元、一般分支附着、零标架和 Freedman 最终识别。请将目标定理是否真正存在、类型是否完全匹配作为完成标准。

`STATUS.md` 和 `checkpoint.md` 保留详细历史，可能提及未打包的原机器路径或历史阶段；当前交付范围以本说明、`HANDOFF_MANIFEST.json` 和实际证据为准。
