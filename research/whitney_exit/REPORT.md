# 从连续填充到实际清盘和弱 Whitney 变形

完整四维拓扑庞加莱 Lean 形式化仍未完成、未提交。本轮完成的是核心几何中的一条实际消费链：给定原始 stationary 边界带和原曲面的正规浸入数据，从连续填充构造同一张最终盘，清除它与 stationary 曲面的全部内部交点，再构造 Whitney 边界数据及整个 moving 源上的弱变形。入口、出口、清盘后的干净内部及 BoundaryData 均在证明中产生。

主要终端为 `HalfDiskWeakWhitneyMove.lean` 的 `exists_halfDisk_weak_whitney_move`。完整清盘性质单独保留在 `HalfDiskActualClearing.lean` 的 `exists_halfDisk_actual_clearing`。

## 消掉了哪些额外输入

1. **真实边界出口。** 在开上半圆上选择避开完整有限异常集的点，实际构造旋转参数的重参数函数，并证明其导数非零。通过光滑截断先把参数延拓为取值始终落在源图 target 内的全局函数，再复合源图逆，得到真正全局光滑的提升曲线。
2. **出口切平面条件。** 原 stationary 三列线性无关，结合 radial 和 phi 的实际导数满射及同一盘的边界 germ，推出所需切平面非包含。没有额外假设这个结论，也没有从三列独立推断四维行列式符号。
3. **每个内部入口。** 同一张盘全内部的差映射导数双射，给出两实际切平面交为零；整个 stationary 源中的纤维唯一性用于构造 StartData，而非仅控制局部纤维。
4. **实际清盘。** 把真实构造的 Position 交给已有有限清盘定理。Unit 单盘实例证明所有“其他盘”条件为空，不对有限角点额外要求光滑或浸入。结果是 stationary 曲面的有限条紧支撑、proper 正则变形链，终态与整张辅助盘的开内部不相交。
5. **实际弱 Whitney 消费。** 清盘保持整条原始边界像的全部纤维及源邻域 germ，因此可以真实限制旧 stationary 图，并由已有边界构造得到 BoundaryData 和整个 moving 源上的弱变形。

所有步骤使用同一个最终半盘 g、同一个有限 E 和实际选择的 q。单位圆盘异常集为 `corners ∪ psi '' E`。边界像被证明恰为原 `σ '' halfBoundary`；原曲面在这个完整像上的所有纤维和 germ 都保留。

末端 moving 变形 G 满足精确公式：

```
G (1,x) ∈ range k ↔ x ∉ range D.patch ∧ m x ∈ range k
```

这里 k 是实际清盘后的 stationary 曲面。G 连续、具有紧支撑，时间 0 前为原映射、时间 1 后稳定。**此 G 的结论是弱连续变形；并未证明它为环境同胚、环境同痕或全程光滑浸入。** stationary 的正则性由另一个明确保留的有限 RegularStep 链给出，不能混为一谈。

## 验证及适用范围

`actual-clearing-bundle-evidence/verification.json` 记录官方 **Lean 4.35.0** 的九源统一验证：从空的新对象目录重编全部九源，全部零诊断；17 项公开声明均只依赖 `propext`、`Classical.choice`、`Quot.sound`。没有新模块对象回退。6044 个真实 import 源头文件、项目配置和复用的非包对象纳入 6778 项哈希检查，前后保持一致。

这是九源作者集成验证，明确复用旧几何、参考库和 Mathlib 缓存，**不是整个传递对象闭包重新编译**。独立复核分三组通过：

- `parameter-tangent-peer-review`：完整重编参数、切平面两源，全部 7 项查询。
- `lift-start-peer-review`：完整重编提升、入口两源，全部 5 项查询；提升另用纯 Mathlib 路径。
- `actual-clearing-peer-review`：完整重编出口、Position、单盘消费者、清盘终端、弱变形终端五源，全部 5 项查询。

每组均由非对应源码作者审读，使用独立输出目录，并明确记录缓存范围。本轮没有验证整个新成果在 Lean 4.36 编译；旧参数映射的 4.36 验证不得扩展为本轮结果。

## 尚未关闭的原题义务

- 全局光滑边界模型 σ、边界单射与浸入、两弧对应的源图、clean 三列、两端符号、整条 stationary 纤维以及直径避让，仍是明确的原始几何输入；尚未从任意 Whitney 圈或原始四维流形构造出它们。
- 原 stationary 曲面的 proper 性、全源浸入、自横截，以及有限正规双点数据仍保留。捕获辅助盘交点不能替代曲面自身双点的全局控制。
- 此终端针对一张辅助盘、stationary 源平面和欧氏四维环境。多盘保护、出口避开其他盘、一般环境流形及完整有限配对消去未由此自动得到。
- 完整 Casson 标准性、圆盘嵌入定理、光滑化及最终识别依赖仍未闭合。这里不是完整 Freedman Lemma 3.1、DET 或原题。

整体工作量估计保持约 10%–20%（中点 15%），独立完成原题的主观信心仍为 5%–10%；九源数量不作为提高完成度的依据。

## 紧接着的工作

`research/whitney_band_nonvacuity/` 的实际非空实例现已完成作者和独立复核：官方 Lean 4.35 整源零诊断，全部 21 条公开声明仅标准公理，18 个 raw band 字段由具体光滑 proper 圆柱模型逐项构造。源哈希为 `8aa5e40d7b1cea5867dcc0e24ff7bfa9c6443d4657ffdf257cfa76b8356e23ca`。其内部本来已干净，只检验输入可实现性，不能冒充一般 Whitney 数据构造或非零清盘步骤。

该有界检验结束。接下来由 `research/parallel_codex/` 的独立分工直接攻击完整相对 Casson 标记、真实 4.4 重新嵌入规格与原穿孔空间的 proper homotopy 构造。新增结果须独立验收后整合；终端启动本身不计数学进展。

其中 `LocalBoundaryLift.lean` 的全局实参数延拓和流形提升两条定理仅依赖 Mathlib，可作为后续整理上游的基础材料，尚未提交 Mathlib。
