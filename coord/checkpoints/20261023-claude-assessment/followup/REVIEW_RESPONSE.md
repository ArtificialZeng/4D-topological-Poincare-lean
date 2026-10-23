# 对 Claude checkpoint 评估的有界核对

评估原件提交：`ff5b22852b7927d7791bd73f776733234b3e3582`。保留原文不覆写。
本附注由 Codex 汇总两项只读源码核对；没有新编译，没有证明整体路线正确，也不是最终数学验收。

## 核对一：N5 与操作后的附着管

**确认有接口缺口。** `claude-q/research/git_claude/actual_same_flow_fived_pullback/source/OriginalFiveDPullback.lean:95–115,189–197` 实际从原 Morse 图、同一流带构造 Ts，再接受 N5。`actual_original_two_handle_closed_gluing/source/OriginalTwoHandleClosedGluingTarget.lean:101–114` 要求 Ts 是微分同胚，并要求其零截面与 belt 的全局交点唯一。`actual_open_collared_footprint/source/CollarPackage.lean:50,98–102` 实际消费全局光滑性、横截性与 N5。一般拓扑 ψ 不能直接填入微分同胚类型。

**必须保留的限定。** Target 中 Ts 是存在量词；其原始来源由实现给出。源码支持“缺少 post-Whitney 拓扑管到当前消费者的桥”，不支持“所有需要消去的情况都空泛”或“任何节点永不可能提供”。`actual_reference_marked_face_union/source/ActualReferenceBaseAdjunction.lean:52` 已有只用保持高度同胚的可复用接口；整个 package 的拓扑迁移尚未证明。具体 Kb/Eb/Ec₂ 当前也可能是 N5 后选择的见证，不能自动视为已无条件提取。

## 核对二：无限 Casson 候选的标架

**确认有真实的比较/识别缺口。** `claude/research/git_claude/raw_one_kink_framing/source/RawOneKinkFraming.lean:164,187,201,226,400–422` 证明整数扭转保留原管契约与像集，而全参数映射可以不同，且子符号的有效附着腿有 ±2 差异。旧 `research/core_casson_target/CandidateTargets.lean:59,88–95` 仍使用原无限塔；corrected 有限对象与成对比较已有独立成果，但本次指定范围中未见把旧无限 candidate 无条件替换的定理。

**不能升级成反证。** RawOneKinkFraming 的比较声明（381、448 行）仍以 `OldExplicitAmbientComparison` 为输入，并未证明其不存在。CandidateTargets 的无限目标是 setwise pair（75–89 行），更强的全参数标记目标另列（81–83 行）。参数映射互异不等于填充空间非同胚。原 `raw_one_kink_framing/REPORT.md:126–136` 明说部分推论依赖未形式化脚注8，是非形式元论证。因此 Claude 评估中“not derivable／refuted in Lean”应读作尚待证明的接口风险，**不能记为 Lean 已反驳原 Casson 目标**。

## 采取的结论

- 保留已有两侧源码与已编译结果，不因评审意见撤销其正确的条件命题。
- 下阶段应先固定“操作后的拓扑附着管”消费者，并验证无限候选与真实零标架塔的对应；这两项应有精确 Target 和旧结果比较。
- 重嵌入/受控收缩的“没有陈述”说法来自被引用计划，评估没有重新核对论文或扫描全工程；应登记为指定候选路线的待核查项，不宣称全库不存在相关任何引理。
- 当前有限目标曲线收尾可以完成；它不关闭 CH、嵌入盘、DET、几何柄消去或 product。
- 不据模型间一致意见更改完整原题状态；原题仍未完成。没有新增总完成百分比或成功概率。
