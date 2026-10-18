# 下一个实际消费者：由 stationary 边界带构造清盘出口

状态更新（2026-10-17）：本规格现已实际证明并消费到清盘和弱 Whitney 变形。见 `research/whitney_exit/REPORT.md` 与九源统一/分组独立证据。下文保留原规格；其中列明不随出口关闭的义务仍然开放。

## 目标范围

为选定的 stationary 成员 f 使用真实 `PreClearingBandData 𝓘(ℝ,Plane) f σ`；单凭终端的 band-or-disjoint 析取不够，因为整边界不交的成员没有这种出口。已构造 g 全局光滑，且在含整个半盘边界的开邻域上等于 σ。有限异常集 E 来自同一 g，参数端使用 `exceptionalParameters E = corners ∪ psi '' E`。

目标是实际构造 q，证明 ‖q‖=1、q 不在上述参数异常集，并给出
`Nonempty (FiniteActualDiskClearing.ExitData f (g ∘ phi) q)`。
不得把 ExitData、所需 boundary lift、参数重整或切平面不包含结论重新放进输入。

## 可复用的实际定理

- `UpperArcCoordinates.lean` 的 `circle_injective`、`hasDerivAt_circle`、`hasFDerivAt_radial` 和 `derivative_injective` 已存在，不重建这些基本结果。
- `HalfDiskParameterGeometry.lean` 的闭盘逆等式、整个边界像及 `HalfDiskParameterDerivative.injective_fderiv_phi`。
- `ActualFamilyEndpointClearing.exists_piecewise_exit_data` 消费真实光滑 boundary lift、其原点浸入、正确旋转 germ、整 stationary 纤维唯一性及切平面非包含。
- `ActualEndpointClearing.exists_exit_data` 与 `BoundaryEndpointSource.exists_boundary_endpoint_source` 可构造实际局部源图与光滑参数化。

## 必须真正完成的连接

1. 在 UpperArc.circle 的开参数区间 (-1,1) 上选择点避有限参数异常；保留整个源的条件，不把有限异常集任意删小。
2. 在单位圆旋转 `boundaryCurve q u` 附近构造实际光滑重参数函数，使其经 phi 后等于 UpperArc.circle 的参数曲线。只用实际局部逆，不假设 phi 全局单射。
3. 通过 stationary 源图获得真实光滑 lift。源图的逆仅在 target 上有光滑性，不能把局部曲线直接称作全局 ContMDiff；若使用要求全局光滑 lift 的旧消费者，需要构造延拓并证明其范围条件。
4. 由 raw `fullFiber` 得整个 stationary 源中的唯一性。由 `stationaryClean`、radial 的已证导数双射、g=σ 的真实 germ 和 phi 的导数双射得所需切平面非包含。
5. 对单位圆旋转参数逐点证明 boundary germ 的等式，再调用实际 ExitData 消费者。

## 不随这个出口关闭的义务

外部曲面全局只有有限正规双点的 `Position.normal`、多辅助盘的交叉保护与 `hqother`、原始 Whitney 几何数据的构造、一般环境推广，以及 DET/Casson 标准性。现有嵌套捕获只控制辅助盘与 f 的交点，未控制 f 自身的全部双点。三个向量在 ℝ⁴ 中线性无关不提供四维行列式符号，出口的非包含条件也不需要这种符号推断。

Claude 咨询008提出 boundary 重参数和 normal 数据的检查重点；其 §Z1–Z5 已接受源码与范围勘误。本文以真实已证接口为准，咨询不是证明。
