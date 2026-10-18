# Milnor 微丛同伦不变性与实际去点流形的切微丛平凡性

本批已经证明 S①，并已进入默认构建的 canonical 主线。原题尚未完成。

## 已证明的数学

对有限维实赋范空间作为纤维、仿紧 Hausdorff 空间作为基底，已形式化 Milnor《Microbundles, Part I》Theorem 3.1 与 Corollary 3.2：同伦映射的拉回微丛具有实际的芽等价；可缩基底上的微丛平凡。证明直接实现原文 §6 的局部开性、近截面缩小、闭覆盖粘合、有限区间拼接及局部有限提升复合，没有保留“存在提升”或“已平凡化”的假设。

原文定位：印刷页 58，证明印刷页 65–69。原文 PDF 与先前阅读记录在 `research/mainline_integration_20261018/source-notes/`。本批没有把普通纤维丛的同伦不变性冒充微丛定理，也不以完整 Kister–Mazur 表示定理为前提。

canonical 实际消费者位于 `stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/ActualMilnorConsumer.lean`：

- `PunctureSmoothing.actualPunctureTangent_isTrivial`：从原来的 `h : M ≃ₕ Sphere4` 和 `p : M` 证明实际去点空间的切微丛平凡，保留其子空间拓扑、真实对角截面及投影。
- `PunctureSmoothing.poincare_of_noncompact_smoothing_and_bare_proper_product`：原有三个深输入的条件归约消除了 S①，只保留非紧四维光滑化与实际五维配边的乘积定理。

后两个输入仍是大量未完成数学。乘积输入仍包含 Casson/DET 与柄消去等问题；参数数量减少不等于剩余工作量很少。S②、任意 Casson 标准性、DET、最终乘积及原题均未在本批证明。

## 编译与公理验收

使用正式 Lean 4.35.0，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`；固定 Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`。

| 验收 | 结果 |
|---|---|
| 整批独立构建环境 | 18 个完整源文件重新编译，0 诊断 |
| 新声明公理闭包 | 全部 262 个已编译声明（含私有/生成声明），其中 95 个公开声明；只有标准三公理 |
| canonical 提升 | 18 个源文件仅修改同批 import 路径，证明体不变；原有 557 个模块源文件不变 |
| 提升后的空目录构建 | 18 个提升源文件与实际总入口重新编译，0 诊断 |
| canonical 公理闭包 | 实际总入口导入的全部 575 模块、13,412 个已编译声明，只有标准三公理 |
| 项目默认 `lake build` | exit 0，5,380 jobs，0 error、0 sorry warning |

默认 Lake 构建重放了 972 条 module-system import 提示，以及旧参考库的 6 条弃用名称提示和 1 条 unused-tactic 提示，共 979 条 warning。这与新增源文件直接重新编译时的 0 诊断不同。`lake-build.json` 的初始提示计数因匹配了错误文本而记为 0，现已按原始日志更正；未为此重跑构建。

整批机械复核使用全新的对象目录，不允许同批旧对象回退；复用了其余既有 native/canonical/reference/package 缓存，不宣称整个旧库全部从零重编译。复核者本人参与了 4 个源文件的实现，所以此项是独立环境的机械验收，不能单独称为整批独立数学复核；另有各作者交叉语义复核、主控阅读和 Claude 第 011 次逐源复核记录。

canonical 提升的第一次构建因新目录遮蔽旧模块根而找不到旧依赖。补齐旧依赖对象链接后通过；没有改动证明源。失败证据保存在 `integration/failed-attempt-1/`。

## 可复查证据

- `SOURCE_FREEZE.json`：18 源冻结 SHA-256。
- `development/final-independent/REPORT.md` 与 `verification.json`：完整独立环境构建、公理清单、实际加载器路径及缓存边界。
- `development/CROSS_REVIEW.md`、`CROSS_REVIEW_COMPOSITION.md`、`MILNOR_ENDPOINT_FINAL_REVIEW.json`：源码语义交叉复核。
- `integration/promotion.json`、`old-canonical-hashes.json`：提升映射与原主线源哈希。
- `integration/verification.json`：提升后的 19 源构建及全部 canonical 声明公理检查。
- `integration/lake-build.json`、`lake-build.log`：默认构建原始记录。
- `development/PROMOTION_REVIEW.md`：另一个执行上下文对提升与验收范围的只读复核。

本批没有给出新的完成度百分比，也没有提交原题。数学进展以已消除的实际输入 S①计。
