# 两侧普通交点：已构造部分与精确范围

本轮实际完成两侧普通性构造，原题及完整 Freedman Lemma 3.1 仍未完成。
工作空间始终是显式欧氏图 `ℂ × ℂ`；证明只用光滑小扰动、紧性、维数界与导数稳定性，
没有调用 DET，也没有假设某个障碍补空间具有 good 基本群。

## 实际构造

`TwoSidedOrdinaryPosition.exists_relative_two_sided_ordinary_position` 的输入为：
一张全局光滑、闭盘上浸入且自横截的盘；有限族全局光滑 proper 浸入
`fᵢ : ℂ → ℂ×ℂ`；每张 `fᵢ` 自身的非对角重合处差映射导数单射；
指定紧内部核心 `K` 上的外部横截性；以及已明确列出的保护区混合三重交避让。

证明真实选出两次扰动，但所有结论同时属于最后一个映射 `g`：

1. 调用既有盘侧 ordinary 构造得到 `d`，并证明存在统一 C¹ 阈值，保住浸入、
   自横截、外部横截与紧核心交点的整闭盘纤维唯一性。
2. 取紧目标区域 `A = cthickening 1 (d '' K)`。新通用定理
   `IsProperMap.finite_doubleValues_of_injective_fderiv_difference` 由 proper 性捕获
   `fᵢ` 的全部候选原像，证明 `A` 内每张曲面的全部多值点像 `Bᵢ` 有限。
3. 新 `FinitePointAvoidance.exists_relative_avoiding_countable_set` 用实际光滑 cutoff
   和低维像避让选择同一个任意小平移，构造 `g`，使 `g(K)` 避开 `⋃ᵢ Bᵢ`。
4. 选取误差小于第 1 步阈值及 1，保住旧性质并保证所有新交点仍在 `A`。
   因而每个 `g(z)=fᵢ(u)`（`z∈K`）在整张闭盘上只有一个盘原像，且在该固定
   `fᵢ` 的整个源 `ℂ` 上也只有一个原像。所有相关交点仍有限且横截。

最终盘的有限异常集从 `g` 的实际自交点对第一投影重新构造。值和导数误差均满足
最初指定的 ε；修改支撑包含于允许开域内的实际紧集，其外整 germ 精确保持。

## 验证与复用

- 两份完整几何源 `FinitePointAvoidance`、`TwoSidedOrdinaryPosition` 在官方
  Lean 4.35.0 fresh 编译零诊断；全部三项公开声明仅使用标准三公理。
  作者证据：`two-sided-ordinary-evidence/verification.json`；复现脚本：
  `verify_two_sided.py`。其他已记录的几何依赖复用已有编译对象。
- `FinitePointAvoidance` 的独立整源及唯一公开声明检查通过，见
  `../finite_point_avoidance_peer_review/REPORT.md`。
- `TwoSidedOrdinaryPosition` 的独立整源及全部两项公理查询也通过，见
  `../two_sided_ordinary_position_peer_review/REPORT.md` 与 `evidence/verification.json`。
- 通用 `ProperSelfIntersections.lean` 同一份源码已通过 4.35.0 / 4.36.0-rc1
  作者检查及 4.35.0 独立检查。它只依赖 Mathlib 和已有通用有限自交证明。

## 没有声称完成的部分

- `K` 只是紧内部核心；全部开盘交点尚未由真实边界领口捕获到 `K`。
- 原保护区混合避让仍是输入，尚未由任意原始 Whitney 圈构造。
- 当前光滑浸入闭盘接口尚未处理保留真实 Whitney 角点的兼容性。
- 外侧唯一性是每个固定 `fᵢ` 的整源唯一性，不是不同 `i` 之间的联合纤维唯一性。
  不同辅助盘的共同交点及跨图册的真实流形装配仍须处理。
- proper 欧氏参数化不能冒充任意原曲面的局部图册；实际任意流形消费者仍未完全接通。
- 尚未构造完整相对 Casson 标准化、DET 或原题识别同胚；不按新增模块数上调完成比例。

用户已授权直接咨询 Claude。当前独立咨询聚焦第三项角点接口，输出应保存在
`../claude_guidance/consultation-004.md`；咨询意见须经源码、原文及 Lean 核验后采用。
