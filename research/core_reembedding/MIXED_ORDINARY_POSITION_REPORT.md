# 混合三重交排除与盘侧普通交点

本轮完成了真实的相对扰动构造，所有输出属于同一张最终盘。它实际消费
Mathlib-only 的低维像避让、紧集避交稳定性及自交导数稳定性。
完整四维拓扑庞加莱定理、完整 Freedman Lemma 3.1 仍未完成。

## 已证明的内容

`MixedTriplePosition.lean` 从两张实际光滑 cutoff 出发，选择同一个联合小参数
`(v₀,v₁)`，扰动同一张盘。坏参数是六维源到八维靶的可微映射像；用 Mathlib
原生 Hausdorff 维数结论及新可数并推论，实际选出任意小的避让参数。
有限覆盖与归纳保住此前区域的避交，最终排除指定紧点对集合上的
`g(z)=g(w)=fᵢ(u)`。修改具有紧支撑，保持浸入，且全局值与导数误差任意小。

相对版本允许保护区存在，但假设初始混合三重交的两条盘分支都在可修改区。
它从实际初始坏集合提取紧邻域，修改该邻域，利用稳定性保住其余部分。
该假设不是从原始 Whitney 边界条件自动得到的。

`OrdinaryDiskPosition.exists_relative_disk_ordinary_position` 将上述结果与原有
横截性结合：给定光滑浸入且自横截的闭盘、有限族 proper 光滑外部曲面，以及
紧内部核心上的外部横截性，可构造任意小的相对 C¹ 扰动，使下列性质同时成立：

- 整张闭盘保持浸入和自横截；
- 外部交点在指定紧核心上有限且横截，外部曲面的源参数没有范围截断；
- 最终盘所有非唯一纤维的源点组成实际有限集 `E`；
- 紧核心上的每个外部交点均避开 `E`，因而在整张闭盘上具有唯一原像；
- 一个紧子集之外的映射 germ 精确不变。

这里 `E` 明确取为最终自交点对集合的第一投影，没有从“存在某个异常集”反推
不存在的逆命题。外部源参数的完整覆盖由 proper 性与初始盘像的统一紧厚化
给出。自交稳定性只在远离对角线的紧点对集合上使用，其适用性来自统一分离半径。

## 验证

`python3 research/core_reembedding/verify_mixed_ordinary.py` 已 fresh 编译上述两份
完整源码，官方 Lean 4.35.0 零诊断；全部九项公开声明的公理查询通过，仅使用
`propext`、`Classical.choice`、`Quot.sound`。证据为
`mixed-ordinary-evidence/verification.json`。

`MixedTriplePosition` 的独立整源编译及全部八项公理查询已通过，见
`../mixed_triple_position_peer_review/REPORT.md`。普通交点消费者的独立整源编译及唯一公开声明公理查询也已通过，见
同目录 `OrdinaryDiskPosition_REPORT.md` 与 `ordinary-evidence/verification.json`。

几何依赖复用已有对象；本轮不声称重新编译全部历史几何依赖。通用基础库的
统一双版本验证独立记录于 `../mathlib_foundations/verification-435-triple/` 和
`../mathlib_foundations/verification-436-triple/`。

## 尚未闭合的原题输入

1. 从真实 Whitney 边界领口导出初始受保护混合三重交避让。
2. 将整个开盘的交点捕获到已处理的紧内部核心，控制过渡区与边界附近。
3. 排除外部曲面自身双点像上的盘交点，以及不同辅助盘与曲面的共同交点。
4. 用原曲面的真实有限图册替代全局欧氏 proper 参数化的限定情形。
5. 构造原 Whitney 圈的完整边界、标架与领口数据，再接实际清盘及消去定理。

本结果只解决盘侧纤维普通性，不声称外部曲面自身的目标纤维唯一，也不把
Casson 柄相对标准性或圆盘嵌入定理算作完成。通用基础适合作为上游贡献候选；
这些几何消费者保留在本项目，不作为 Mathlib 基础模块的依赖。
