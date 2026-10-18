# 实际参数桥与清盘后弱 Whitney 操作：已验证范围

四维拓扑庞加莱定理的完整 Lean 形式化仍未完成，未提交。这里完成的是原路线中的一条具体接口。

## 已真正接通的内容

`ActualHalfDiskBoundaryData.lean` 从原连续 clean 半盘、光滑边界 germ、两张曲面的实际源坐标构造完整 `BoundaryData`，并调用 `D.exists_move`。构造保留原盘映射，不将内部替换为边界 germ。

`ClearedBoundaryTransfer.lean` 把有限清盘输出的完整边界纤维与源 germ 用于 `interior {x | k x = f x}`，实际限制 stationary 源坐标；清盘后的 proper 性直接从 `FamilyPosition` 提取，再导出闭映射性。整条弧、所有边界纤维与开直径排除均已转移。

新的 `HalfDiskParameterMap.lean` 给显式全平面参数 φ：全局连续，在两个角点以外全阶光滑。它在闭单位盘非角点的真实开邻域上等于 vertical 公式。`HalfDiskParameterGeometry.lean` 给整个闭盘与上半盘的实际同胚、开内部与完整边界的精确像，以及两条完整边界弧逐参数公式；不声称 φ 是整个平面的同胚。`HalfDiskParameterDerivative.lean` 用实际局部左逆证明闭盘非角点处导数单射。

`HalfDiskParameterComposition.lean` 证明 φ 在整个平面中只有那两个角点能映到角点，因此不会将原盘角点异常拉回到额外直线或半轴。`HalfDiskClearingInputs.lean` 真正构造新有限异常集 `corners ∪ psi '' E`，传输全平面有限角点光滑性、闭盘浸入、完整纤维唯一性、有限内部交点，以及全部内部/边界图像。

终端 `ParameterizedClearingBoundaryData.exists_boundaryData_and_move_of_parameterized_clearing` 消费同一个 `δ i₀ = d ∘ phi`。前一版本的两个图像包含前提已由上述公式证明，从签名删除。它继而实际调用清盘边界传输及完整弱 Whitney 消交，给整个 moving source 上紧支撑连续同伦和精确 stationary 交点删除公式。

## 编译与审查

- 官方 Lean 4.35.0：旧边界带22源+初始消费者3源 fresh25/all130，通过。
- 清盘传输：fresh1/all2，作者与独立检查通过。
- 参数与消费：六源从空对象目录统一重编，全部零诊断；全部58项公开声明仅依赖 propext、Classical.choice、Quot.sound。见 `parameter-bundle-evidence/verification.json`。
- 参数 Map 的独立完整源码/全部33项检查通过；root 的 Composition、ClearingInputs、最终消费者三源独立 fresh/all8 通过，且其 Map/Geometry/Derivative 三依赖也重新编译。见 `parameter-peer-review/map/` 与 `parameter-peer-review/composition/`。
- Geometry 全文由 root 另行核对：双逆仅用于闭盘、严格内部双向映射和整边界像确由实际 φ 推出。Derivative 全文由另一代理另行核对线性左逆推导。统一六源门禁是作者集成，不冒称全部58项另有一轮独立公理门禁。
- 同一冻结 Map 源码在严格 Mathlib-only 的隔离 Lean 4.36.0-rc1 环境通过完整编译，零诊断，全部33项公开声明仅标准三公理；4801个实际依赖源码头与4833项跟踪哈希保持不变。证据为 `parameter-map-436/verification.json`。这是 Map 单源的作者验证，不代表完整六源消费链已在4.36验证。

## 尚未由原题假设供给的条件

1. 原配对 Whitney 弧、完整光滑边界 germ、两张曲面的源坐标及 clean 角点几何。
2. 原半盘 d 的相对光滑化、浸入与有限普通自身/外部交点同时成立的实际构造。输入传输定理仍要求 d 在全平面除两个角点外光滑，并要求旧有限异常集外的浸入和完整纤维唯一性；它没有从任意连续盘凭空产生这些条件。
3. 所有实际清盘入口的选定普通边界出口、跨盘保护和横截性。新消费者使用 `FamilyPosition`、清盘后的 disjointness 与 `BoundaryAgreement`，即既有清盘定理的精确输出；没有声称原始问题已自动提供清盘入口。
4. 一般四维环境中的边界带实现。现 band 构造仍在 ℂ² 中。
5. 弱 Whitney 操作的正规同伦与新生自交对记录，以及更深的 Casson 标准性、DET、光滑化与识别链的未消去参数。

Claude 的咨询005和006促成了接口核验；其中全局 smoothness 与“不可能延拓”的判断被具体公式和类型检查纠正，Claude已在006的X1–X4接受勘误。意见不是证明依据，最终计入的结果以上述 Lean 源与实际证据为准。
