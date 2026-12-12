> **归档说明（2026-12-08 — 已被 `poincare4d_modern/` 完整证明取代，`ROOT READY`）**：本目录属于 2026 年 10 月第一代探索阶段的历史辅助工程，完整保留以供溯源与依赖复现。**原题 `poincare_4d_topological` 已于 2026-12-08 在第二代现代 BKKPR 架构 [`poincare4d_modern/`](../../poincare4d_modern/) 中 100% 无条件证明完成并通过独立净室根闸门（`4,608` 文件、`151,778` 内核常量、仅标准三公理）**，详见仓库根目录 [`README_zh-CN.md`](../../README_zh-CN.md) 与 [`STATUS.md`](../../STATUS.md)。以下保留本子目录当时的历史说明。

# 四维拓扑庞加莱形式化：正式版辅助工程

完整原题 `poincare_4d_topological` 的 Lean 形式化尚未完成。本目录的成功构建
只认证已列出的辅助声明，未向网站提交。

当前 527 个本地模块及另列的 41 个最小参考依赖模块已在核实的官方正式版
[Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0)
实际构建通过，5330 jobs；8834 项传递公理查询全部通过，仅依赖
`propext`、`Classical.choice`、`Quot.sound`。源码扫描没有 `sorry`、`admit`
或新增 `axiom`，核验期间源码哈希稳定。

## 当前 checkpoint：527 模块 /8834 项检查

从已交付的 511 快照起，已完成并合入全 ℝ³ 开图、保持整个原闭球参数的环境拉直，以及实际单 kink 父模型到显式标准两足识别商的同胚。最后一项保留全部折回纤维、共同的完整足部参数和整条法向闭盘管，圆周参数精确为原参数减去 3/4。

独立几何补空间的真实极坐标及 `Circle × D³` 识别也已合入。新完成的 `StandardSliceCut` / `StandardSliceCutBall` 给出它的真实切开四维球、全部折回纤维，以及同一坐标下整足部和整条参考管位于实际 S³ 的证明。`StandardCapAttachment` 将整个径向体同胚到圆柱，并把每个球冠附着盘点精确送到 `(1,w)`，包括盘边缘。`SquareThreeSideStraightening` 另以实际环境同胚把方形三边拉直到一个区间，并逐点固定全部复法向参数。

本次累计新增 **16 源 /263 项公开声明**，均经过作者与独立完整源码复核后合入。统一构建 **5330 jobs**；**527 本地模块 + 41 参考模块 /8834 项公理查询**通过，607 项记录哈希不变。实际参考闭包仍为 733 个 qinz 模块与 41 个 PoincareLib 模块，无必要源码或对象缺失。最新证据见[切开球与方形拉直集成](../../research/build435stable/standard-slice-and-square-integration.json)、[保留全盘标记的径向体坐标集成](../../research/build435stable/standard-cap-attachment-integration.json)及[统一核验](../../research/build435stable/main-verification.json)。

当前研究分支正在把上述坐标组合成同一个保持所有足部和管参数的标准四维球比较。长圆柱的全环境延拓与整个平面的球面中心投影图（2 源 /25 项）也已完成作者与独立核验并合入；同一个实际球面同胚保留所有长圆柱参数。三角形乘圆盘的实际四维径向球坐标和切开空间的完整标记运输也在构造。原四维流形的受控几何实现、Casson 相对识别及完整四维定理仍未完成，未提交。模块数量不能换算为整体完成百分比。

以下为保留的历史进展记录；其中“尚未完成”等状态以本段与最新机器证据为准。

## 历史记录：493 模块时的真实边界同胚与完整覆盖

[切开边界同胚](Poincare4D/FoldBoundaryHomeomorph.lean)将实际三球面去掉两个完整足部后的空间，同胚到原物理边界去掉切面后的空间，正反映射都保留原折回映射。边界判据在所有原商空间代表上证明，不限于连接管。

[完整边界覆盖](Poincare4D/DumbbellBoundaryCover.lean)证明每个实际球边界点都属于原足部远离附着盘的边界、两个原接缝圆，或严格内部时间处的整个管侧面。没有增加覆盖或局部平坦性假设。

5 份源码、52 项公开声明经作者及独立完整源码复核后合入，原 488 份证明体不变。统一验证通过：**493 个本地模块、41 个参考依赖、5296 jobs、8282 项公理查询**，573 项哈希稳定。见[集成记录](../../research/build435stable/fold-boundary-and-cover-integration.json)。三球面管侧面图及全边界图的最后连接正在核验，全局领圈及原四维识别仍未完成，未提交。

## 此前维护：整管的真实开放延拓与圆柱边界坐标

[显式生成管](Poincare4D/ExplicitPeriodicTube.lean)现在从更强的存在性定理选择半径，保留原证明已经构造出的开邻域。新的 `ambientTube` 是实际周期族的开放嵌入，覆盖整个闭法向圆盘，并在所有圆周参数和全部闭盘参数上逐点等于同一个 `tube`。原有 25 个接口的类型保留，新增 16 项公开声明；没有增加所需开放延拓或局部可逆性的假设，也没有声称新旧任意选取的半径数值相等。

这项修改先经作者和独立完整源码核验，再在完整源码副本中重新编译全部 47 个受影响模块，所有消费者正文保持不变，25 个旧接口的类型输出逐字一致。8198 项聚合公理检查通过后才迁入主工程并再次统一验证。见[维护记录](../../research/build435stable/explicit-periodic-tube-margin-integration.json)。历史弱选择源码保存在此前的 486 模块恢复快照中。

[圆柱边界坐标](Poincare4D/PeriodicCylinderHalfSpace.lean)另外给出任意正半径、任意圆周位置和任意法向边界相位处的真实局部半空间图，整个图定义域满足闭盘成员判据。该源及 21 项公开声明经过作者与独立完整源码验证。该批完成后统一基线为 **487 个本地模块、41 个参考依赖、5290 jobs、8219 项公理查询**，567 项源码及配置哈希稳定，仅标准三公理。

[实际管侧面图](Poincare4D/PeriodicTubeSideHalfSpace.lean)已合入：任意圆周位置和整个法向边界圆上均有真实环境半空间坐标，整个图定义域中的管成员性由实际开放延拓的单射性及完整闭盘限制公式导出。该源的 11 项公开声明经作者与独立复核后通过主工程验证。最新基线为 **488 个本地模块、41 个参考依赖、5291 jobs、8230 项公理查询**，568 项哈希稳定。见[集成记录](../../research/build435stable/periodic-tube-side-halfspace-integration.json)。

当前这一图的环境是原 `BoundarySpace`。切开后的 S³ 边界运输、全局双侧领圈、完整 Kirby 标架比较、Casson 实现和相对标准性仍未完成。**完整四维原题仍未完成，未提交。**

## 此前完成：实际端接圆边界图与远离接缝的足部图

[完整并集成员判据](Poincare4D/CutSeamUnionMembership.lean)在真实开邻域中识别整个 `sphereBall` 的像；[实际接缝图](Poincare4D/CutSeamEdgeChart.lean)将每个原端接圆上的点送到零，并在整个图定义域内把并集成员性化成法向坐标非负。[实际标记边界](Poincare4D/CutSeamEdgeBoundary.lean)进一步将同一个 `sphereBoundary` 精确识别为零坐标平面，环境内部识别为严格正半空间，包含完整的图像等式。

[单位球边界图](Poincare4D/UnitBallHalfSpace.lean)由真实线性等距反射和显式连续平方根变换构造；[足部环境图](Poincare4D/FootAwayHalfSpace.lean)将其运输到原三球面，在排除整条连接管及另一足部的开邻域中处理所有离开闭附着盘的原足部边界点。整个源上的成员判据均由实际构造证明，没有把所需图册或局部平坦性作为假设。

相对 477 基线新增 9 份源码、97 项公开声明，均经作者及独立完整源码核验。统一结果为 **486 本地模块、41 参考依赖、5289 jobs、8182 项公理查询**，566 项记录哈希稳定，仅标准三公理。见[整体并集集成](../../research/build435stable/cut-seam-whole-union-integration.json)、[实际半空间图集成](../../research/build435stable/cut-seam-edge-halfspace-integration.json)及[边界与足部图集成](../../research/build435stable/cut-seam-boundary-and-foot-away-integration.json)。

原管侧面的开放延拓已通过上方所述的半径选择维护完成。管侧面到切开三球面的边界运输、全局双侧领圈、完整 Kirby 标架比较、原四维流形中的 Casson 实现及相对标准性仍待完成。**完整原题仍未完成，未提交。**

## 此前完成：原连接管的坐标比较、实际邻域定位与边缘参数模型

[完整原管坐标](Poincare4D/CutTubeHemisphereRead.lean)保留两个端点、两个符号和整个闭复圆盘参数；[三维接缝开图](Poincare4D/CutSeamSpatialChart.lean)给出真实开嵌入，并在原端盘上逐点一致。[原管比较](Poincare4D/CutSeamTubeComparison.lean)进一步证明端点附近整条原管与该图逐点相等，并为每个闭盘参数实际产生正时间邻域和所需的源条件。

[足部单侧判据](Poincare4D/CutSeamRadialSide.lean)从真实变化半径 `r/L` 推出选定足部的成员性恰为 `s ≥ 1/2`。[实际邻域定位](Poincare4D/CutSeamLocalization.lean)构造同一三球面中的开邻域，排除整个另一足部和所有不需要的管参数，并证明整个 `sphereBall` 像在该邻域内的精确分解。[圆盘边缘参数坐标](Poincare4D/CutSeamCornerFlat.lean)另给两个真实三维开嵌入，把参数条件 `s ≥ 1/2 或 ‖u+iv‖ ≤ δ` 化成非负半空间坐标，覆盖每个参数圆周点。

相对 469 基线新增 8 份源码、106 项公开声明，均经作者和独立完整源码复核。最新统一验证为 **477 本地模块、41 参考依赖、5280 jobs、8085 项公理查询**；557 项记录哈希不变，仅标准三公理。参考闭包仍为 733 个 qinz 模块与另列的 41 个 PoincareLib 模块，必要源码与对象齐全。见[管坐标与三维图集成](../../research/build435stable/cut-tube-and-spatial-chart-integration.json)、[单侧判据、比较与定位集成](../../research/build435stable/cut-seam-side-comparison-localization-integration.json)、[边缘参数模型集成](../../research/build435stable/cut-seam-corner-flat-integration.json)。

该批次之后，完整并集成员判据、实际端接圆的环境半空间图及边界零平面识别已在上方所述批次完成。全局双侧领圈、完整 Kirby 标记、四维 Casson 实现及相对标准性仍未完成。**原四维定理的 Lean 形式化仍未完成，未提交。**

## 此前完成：实际球边界识别与接缝坐标

[实际球边界](Poincare4D/DumbbellBoundary.lean)证明原嵌入三维球的环境内部恰为开球像、环境前沿恰为整个二维球面像，并给出保留原参数的边界同胚；[边界分片](Poincare4D/DumbbellBoundaryPieces.lean)保留原连接管和两个足部的完整边界判据。

[切面领圈公式](Poincare4D/CutPlaneRoof.lean)计算真实半领圈逆参数及吸收长度。[全端面平面逆图](Poincare4D/CutFacePlanarChart.lean)证明原平面映射在整个中间端面、所有实横向参数处都有真正局部逆。[径向坐标](Poincare4D/CutSeamRadialCoordinates.lean)给出实际开放定义域上的全局同胚；[法向坐标](Poincare4D/CutSeamNormalCoordinates.lean)保留随长度变化的真实半径 `r/L`，证明相应三维坐标映射为开嵌入。

相对 463 基线新增 6 份源码、101 项公开声明，均经作者和独立完整源码复核。最新统一验证为 **469 本地模块、41 参考依赖、5272 jobs、7979 项公理查询**；549 项记录哈希不变，仅标准三公理。实际引用的 qinz 参考闭包为 733 个模块，另有 41 个 PoincareLib 模块，必要源码与对象齐全。见[边界与平面输入集成](../../research/build435stable/dumbbell-boundary-and-seam-inputs-integration.json)及[径向与法向集成](../../research/build435stable/cut-seam-radial-and-normal-integration.json)。

这些结果尚未补齐整个并集的环境局部平坦性、全局双侧领圈、带完整标记的 Kirby 比较，或原四维流形中的 Casson 实现与相对标准性。**完整原题仍未完成、未提交；模块数量不能换算为整体完成百分比。** 对沿当前路线独立完成整个形式化的主观信心仍低于 10%，不是统计校准的概率。

## 此前完成：完整实际附着对归一与实际并集的三维球识别

[完整附着参数归一](Poincare4D/CocoreStandardAttachment.lean)把原 `tubeCutDisk negative w` 逐点送到整个单位圆柱端面 `(1,w)`，保留每一个原复数法向参数及闭盘边缘。它实际复用了参考仓库的平面闭圆盘延拓，经同一立体投影坐标紧化为球面同胚，再延拓为闭球同胚；所有半径、定义域和极点避让条件均由已构造的图册证明，没有增加想要的标准性或同胚假设。

[实际并集的球识别](Poincare4D/DumbbellBall.lean)据此把原 `JoiningSpace negative` 的完整商拓扑识别为 `[0,3] × Disk negative`，再识别为真实欧氏闭三维球。`dumbbellBall` 给出原两足与连接管的**整个几何并集**（原子空间拓扑）到该球的同胚；`sphereBall` 是同一三球面中的闭嵌入，保留原完整管和足部的参数公式。这一内在三维球识别现已证明。

相对 451 基线新增 12 份源码、230 项公开声明，经作者与独立完整源码复核后合入。统一验证为 **463 本地模块、41 参考依赖、5174 jobs、7878 项公理查询**；543 项记录哈希不变，仅标准三公理，无 `sorry`。当前真正引用的 qinz 参考闭包增至 729 个模块，另有 41 个 PoincareLib 模块，必要源码与对象齐全。见[参考平面延拓实编译审计](../../research/planar_extension_reuse/REPORT.md)、[实际并集独立复核](../../research/cocore_standard_attachment_peer_review/REPORT.md)和[最新集成](../../research/build435stable/actual-dumbbell-ball-integration.json)。

剩余的是这个嵌入球的环境边界局部平坦性、补空间及完整标记的标准位置、Kirby 零标架，以及原四维流形中的 Casson 实现和相对标准性。内在球识别不自动给出这些结论。**原四维拓扑庞加莱定理的 Lean 形式化仍未完成，未提交。**

## 此前完成：实际球面标记与完整余核心的环境球图

[切开四维球](Poincare4D/CutParentBall.lean)保留原完整余核心、生成管和折回纤维；[球面生成管](Poincare4D/SphereCutTube.lean)证明整个管位于同一三球面。[实际粘合空间](Poincare4D/CutDumbbell.lean)与两足及连接管的真实并集同胚，该批尚未识别为三维球，本轮已在 `DumbbellBall` 中补齐。[球面嵌入](Poincare4D/DumbbellSphere.lean)保留完整端盘参数。

[余核心球](Poincare4D/CocoreBall.lean)及[环境球图](Poincare4D/CocoreBallNeighborhood.lean)证明：每一个实际足部是一个完整闭三维球在三球面中的像，同一开放环境图将开球和二维球面分别映到其在整个三球面中的内部及前沿。[附着高度](Poincare4D/CocoreAttachmentHeight.lean)另证明原端盘的高度函数是全实轴同胚。这些结果保留完整参数，但尚未证明两个足部与连接管的同时标准位置或 Kirby 零标架。

相对 440 基线新增 11 份源码、224 项公开声明，均经作者与独立完整源码复核后合入。统一验证为 **451 本地模块、41 参考依赖、5016 jobs、7648 项公理查询**；531 项记录哈希不变，仅标准三公理，无 `sorry`。参考闭包为 qinz 的 591 个模块和另列的 41 个 PoincareLib 模块，必要源码与对象齐全。见[最新集成](../../research/build435stable/cocore-ball-neighborhood-integration.json)和[统一验证](../../research/build435stable/main-verification.json)。

完整原题仍未完成、未提交。2026-10-17 对沿当前路线自主完成整个工程的主观信心仍低于 10%；这不是经过校准的概率，也不涉及已知数学定理是否成立。

## 此前完成：切开模型的实际闭交叉同胚与完整生成管

[半空间领圈](Poincare4D/HalfOutsideCollar.lean)给出保留完整端口参数的实际同胚。[切开模型比较](Poincare4D/CutParentCross.lean)据此把实际单 kink 切开空间识别为扩大的闭交叉模型，全部粘合关系及覆盖已证明。[闭交叉到四维球](Poincare4D/ClosedCrossBall.lean)另行给出显式径向同胚，包含原点连续性和全部边界。[切开生成管](Poincare4D/CutGeneratorTube.lean)把原完整生成管提升为闭嵌入圆柱，精确保留两端余核心圆盘和全部交集。

本次累计新增 13 份源码、196 项公开声明，经作者与独立完整源码复核后合入，原 427 份证明体不变。统一验证通过：**440 本地模块、41 参考依赖、5005 jobs、7424 项公理查询**；520 项记录哈希不变，仅标准三公理。参考闭包为 qinz 的 591 个模块及另列的 41 个 PoincareLib 模块，必要源码和对象齐全。

该批之后，`CutParentBall` 已完成作者与独立复核，并合入上面所述的 451 模块基线。实际标记的同时标准位置、父 Kirby 零标架、环境 Casson 实现及相对标准性仍未完成。原题最终同胚没有闭合，未提交；无法由模块数量估算整体完成百分比。

## 此前完成：实际余核心、整管切面与切开商空间

[实际余核心](Poincare4D/ParentCocore.lean)给出单 kink 父模型中完整闭三维积的闭嵌入、精确商映射原像及相对边界。[整管切面](Poincare4D/GeneratorCocore.lean)证明整个生成圆管恰在原正向圆周参数 3/4 处穿过该余核心，保留完整法向盘公式，并计算实际正向参数导数。[切开商空间](Poincare4D/CutParent.lean)构造紧 Hausdorff 空间及折回映射，证明折回的全部非平凡纤维恰为同一余核心参数的两份副本。

3 份源码、82 项公开声明经作者及独立复核后合入，原 424 份证明体不变。统一验证为 **427 本地模块、41 参考依赖、4991 jobs、7228 项公理查询**；507 项记录哈希不变，仅标准三公理。见[集成证据](../../research/build435stable/actual-parent-kirby-bridge-integration.json)。切开空间到闭四维球的同胚、实际 Kirby 标架比较及完整原题仍待完成，未提交。

## 此前完成：完整边界标记的零交数截面与标准 Kirby 参考

[有限修正外标记](Poincare4D/FiniteCorrectedOuterMark.lean)给出整个闭实心环面的实际整数扭转、法向旋转、中心固定及边界保持。[带标记截面](Poincare4D/FiniteMarkedField.lean)由连续显式公式构造，保留全部孔邻域及正则零点；[完整边界公式](Poincare4D/FiniteMarkedPushOff.lean)证明整个推离边界逐点等于上述修正标记，包含零法向参数和闭盘边缘，同时导出实际符号交数为零。

[标准 Kirby 参考](Poincare4D/StandardKirbyReference.lean)在真实单位三球面中构造标准核心圆、整个闭管及补集坐标，证明常值非零法向平行圆在核心补集中零伦，整数扭转平行圆的原生绕数等于扭转数。实际父模型与此参考模型的比较尚未完成。

本轮 7 源、157 项公开声明通过作者与独立完整源码复核，原 417 份证明体保持不变。统一验证通过：**424 本地模块、41 参考依赖、4988 jobs、7146 项公理查询**；504 项记录哈希不变，仅标准三公理，无 `sorry`。见[外标记集成](../../research/build435stable/finite-corrected-outer-mark-integration.json)、[标准参考集成](../../research/build435stable/standard-kirby-reference-integration.json)和[带标记截面集成](../../research/build435stable/finite-marked-section-integration.json)。这些结果未证明全域光滑或环境同位、父 Kirby 零标架、环境中的 Casson 实现、相对 Casson 标准性或原题最终同胚。完整原题仍未完成，未提交。

## 此前完成：有限修正截面、实际坐标符号与零交数

[有限修正截面](Poincare4D/FiniteCorrectedField.lean)已由明确公式构造，整个孔邻域保持指定非零法向值；它恰有每个 kink 两个正则零点，实际法向指标等于各 kink 符号和的负两倍。[实际坐标读取](Poincare4D/ChartReadCount.lean)从真正的坐标图逆映射读取两张曲面的导数，证明任取包含实际交点的物理坐标图，得到的符号计数相同。

[修正推离](Poincare4D/FiniteCorrectedPushOff.lean)进一步证明该实际映射与原核心盘恰有 `4*n` 个不同几何交点，其符号和为零，整个边界法向绕数为各 kink 符号和的负两倍。其他满足已声明条件的有限正则零计数法向场，其真实边界与该构造边界在整个核心补集中同伦。包含零个 kink 和任意非零复法向参数。

本轮 9 源、137 项公开声明通过作者及独立完整源码复核后分两批合入，原 408 份证明体不变。统一验证通过：**417 本地模块、41 参考依赖、4981 jobs、6989 项公理查询**；497 项记录哈希不变，仅标准三公理，无 `sorry`。见[构造与坐标集成](../../research/build435stable/finite-correction-chart-read-integration.json)及[实际推离集成](../../research/build435stable/finite-corrected-push-off-integration.json)。这些结果尚未证明首选标架、环境同位、环境中的 Casson 实现、相对 Casson 标准性或原题最终同胚。完整原题仍未完成，未提交。

## 此前完成：有限模型的实际外围同伦

[实际外围曲线](Poincare4D/FinitePeripheralHomotopy.lean)现已对任意有限 kink 构造为整个真实核心补集中的闭嵌入圆。非零法向值避开整个核心由完整交点分类推出；同伦全过程保留原外圆参数并处在真实补集中。两个符合条件的有限正则法向场，只要实际计数相等，其真实推离边界就在该补集中同伦，特别包含两个计数都为零的情形；无需共同法向基点，包含零个 kink。

本批 1 源、14 项公开声明通过作者及独立完整源码复核后合入；原 407 份证明体不变。最新统一验证为 **408 本地模块、41 参考依赖、4972 jobs、6852 项公理查询**，488 项记录哈希不变，仅标准三公理。[集成记录](../../research/build435stable/finite-peripheral-homotopy-integration.json)。本结论不包括补集中同伦的逆分类、环境同位或首选标架。完整原题仍未完成，未提交。

## 此前完成：有限 kink 的完整内部图册定向、交点计数及边界绕数

[真实接缝开图](Poincare4D/FiniteSeamCharts.lean)包含整个粘合接缝，并与原有限商空间逐点对应。[全部图册重叠](Poincare4D/FiniteOrientationTransitions.lean)穷尽局部、外部和接缝三类图的九种有序组合，证明每个真实重叠上的仿射转换及其行列式为 +1。[完整覆盖](Poincare4D/FinitePhysicalInteriorCover.lean)证明这些图的像之并恰为整个物理边界的补集，包含零个 kink。[导数运输](Poincare4D/FiniteFrameTransport.lean)证明两张片同时经过上述真实转换时，有序导数框架的行列式和符号保持。

[有限实际计数](Poincare4D/FiniteSignedCount.lean)先证明参数到真实交点的一一对应，再在几何交点集合上逐点求和。整个孔区的非零常值条件、非零外边界、有限正则零点均由自然假设提供；零点处完整开邻域及交叉处真实局部公式单独证明，未把图册存在或预期计数作为输入。

[有限边界公式](Poincare4D/FiniteBoundaryWinding.lean)读取原外标记的整个法向值，证明

`实际符号计数 = 实际边界法向绕数 + 2 × 各 kink 符号之和`。

因此计数为零当且仅当绕数等于上述符号和的负两倍；对同一有限符号族，两个允许的场计数相等当且仅当边界绕数相等。无需共同基点、指定边界相位或相同孔区常值，零个 kink 也包含在内。结论仍属于有界连续、全孔常值且零点有限正则的法向图类。

6 份新源、77 项公开查询经作者及独立完整源码复核后合入，原 401 份证明体不变。统一验证通过：**407 本地模块、41 参考依赖、4971 jobs、6838 项公理查询**；487 项记录哈希不变，仅标准三公理，无 `sorry`。参考导入闭包仍为 qinz 的 590 个模块及另列的 41 个 PoincareLib 模块，必要源与对象齐全。[集成记录](../../research/build435stable/finite-orientation-count-winding-integration.json)。

此前提出的真实逆坐标读取下的符号比较、一般有限零计数修正截面及核心补集中的有限外围同伦，现已在上述最新批次完成。任意环境扰动不变性、孩子首选经线与父 Kirby 零标架、环境插入、相对 Casson 标准性和原题最终同胚仍未完成。完整原题未完成，未提交。

## 此前完成：一般绕数—计数公式及有限 kink 的实际几何

[球与边界度数](Poincare4D/BallBoundaryDegree.lean)从真实相对同调连接映射的自然性，证明任意正半径闭球上的连续映射只要整个边界非零，其球度数就等于实际归一化边界球面映射的度数。[复法向场](Poincare4D/ComplexBoundaryDegree.lean)沿同一个实线性等距坐标运输零点与导数，接到有限正则零点的符号和。

[同调与绕数](Poincare4D/CircleHomologyAction.lean)由实际正向圆周路径、Hurewicz 满射与自然性、整数系数及约化同调比较推出球面度数等于 Mathlib 原生绕数；没有假设所选同调生成元的正负方向。[任意基点比较](Poincare4D/CircleDegreeWinding.lean)通过真实平移同伦与原生提升的端点差公式去除目标基点限制，最终得到一般复法向指标等于实际边界绕数。

[实际交点公式](Poincare4D/BoundaryWindingFormula.lean)证明，在单 kink、有界连续且整个两孔邻域取同一非零值、边界非零并且零点有限正则的法向图类中，真实交点符号和等于真实边界法向绕数加上两个原交叉点的符号。因此计数为零**当且仅当**绕数为正 kink 的 −2 或负 kink 的 +2；无需边界基点取正实数，也无需两个场具有共同基点。[自由同伦](Poincare4D/FreeNormalLoopClassification.lean)进一步证明同一去零法向盘中，绕数相等的任意两个圆周映射存在实际同伦，并给出整个实际核心补集内的外围曲线同伦。

[有限 kink 推离](Poincare4D/FiniteNormalPushOff.lean)已对任意有限个 kink 和任意逐个符号构造真正联合连续的推离；零截面等于原核心，整个外边界保留实际法向值。[完整交点分类](Poincare4D/GeneralFiniteNormalSection.lean)证明上述全孔常值条件下，全部实际交点恰为互不重合的法向零点像和每个 kink 的两个交叉点，包含零个 kink。[真实局部坐标](Poincare4D/FiniteNormalCharts.lean)与[零点邻域](Poincare4D/FiniteZeroGerms.lean)给出整个开邻域中的推离及核心公式，交叉项和零点项的导数均来自真实映射。

17 份新源、212 项公开声明通过作者及独立完整源码复核后合入，原 384 份证明体不变。统一构建通过：**401 本地模块、41 参考依赖、4965 jobs、6761 项公理查询**；481 项记录哈希不变，仅标准三公理，无 `sorry`。实际参考导入闭包为 qinz 仓库 590 个模块及另列的 41 个 PoincareLib 模块，必要源与对象均齐全。[集成记录](../../research/build435stable/degree-winding-finite-push-off-integration.json)。

有限模型全部图册的定向相容及全局有向计数、孩子首选经线与父 Kirby 零标架、任意环境扰动不变性、相对 Casson 标准性及原题最终同胚仍待完成。外围自由同伦不是环境同位。完整原题未完成，未提交。

## 此前完成：边界绕数、实际外围曲线与零计数

[法向环路分类](Poincare4D/NormalLoopClassification.lean)证明实际去零法向圆盘中的两个带同一基点环路，原生绕数相等当且仅当它们带基点同伦。[实际边界同伦](Poincare4D/BoundaryNormalHomotopy.lean)通过真正的路径—圆圈对应，把该等式变成整个外源圆上的联合连续非零同伦。

[外围曲线](Poincare4D/ActualPeripheralHomotopy.lean)是实际外标记中的闭嵌入圆，已证明其像避开整个实际核心盘；绕数相等给出的比较同伦全程位于该核心的补集。[计数消费者](Poincare4D/BoundaryWindingCount.lean)逐点识别法向场的整个真实推离边界与这条外围曲线，证明共同基点下边界绕数相等足以推出实际交点符号和相等。对正实参考法向参数，绕数等于已计算的修正整数（正 kink 为 −2，负 kink 为 +2）时，每个符合条件的有限正则法向场都有零符号计数，其外围曲线与修正曲线在实际核心补集中同伦。

这条证明使用实际环路分类和边界同伦，不依赖尚未证明的一般球度数—绕数比较。结论仍限于单 kink、两孔整个邻域保持指定非零法向值的法向图类，并保留共同基点或正实参考基点条件；尚未证明环境同位、任意环境扰动不变性或完整的孩子及父侧首选零标架。

新增 4 源、24 项公开声明经作者及独立完整源码复核后合入，原 380 份证明体保持不变。统一核验通过：384 本地模块、41 参考依赖、4945 jobs、6549 项公理查询；464 项记录哈希不变，仅标准三公理，无 `sorry`。[集成记录](../../research/build435stable/boundary-winding-count-integration.json)。完整原题未完成，未提交。

## 此前完成：一般法向指标与实际交点计数的边界不变性

[复法向指标](Poincare4D/ComplexNormalIndex.lean)直接复用参考库的局部度数定理，证明有限非退化零点的符号和在边界相等或实际非零边界同伦下不变。坐标、零集及实际导数行列式经同一个复平面—欧氏平面等距映射运输。

[一般法向场推离](Poincare4D/GeneralNormalSection.lean)在单 kink 模型中给出真实推离：法向场在两孔的整个邻域等于同一非零参数，全部交点恰由法向零点和两个原交点组成。[真实局部坐标](Poincare4D/GeneralZeroGerms.lean)由连续性、非零边界及孔区条件导出，实际图与核心盘的有序导数行列式等于法向导数行列式。

[实际符号计数](Poincare4D/RegularPushOffCount.lean)在完整几何交点集合上逐点求和并证明参数唯一，无重复计数。[边界不变性](Poincare4D/RegularPushOffInvariance.lean)将其识别为法向指标加上两个交叉项，进而证明该法向场类中的固定边界和非零边界同伦不变性。任意满足这些条件、且与已构造修正截面边界相同的有限正则法向场，其实际符号计数均为零。

本批 8 源、104 项公开声明通过作者及独立完整源码复核后合入，原 372 份证明体保持不变。统一核验通过：380 本地模块、41 参考依赖、4941 jobs、6525 项公理查询；460 项记录哈希不变，仅标准三公理，无 `sorry`。[集成记录](../../research/build435stable/regular-normal-index-integration.json)。实际导入了参考仓库 587 个模块和另列的 41 个 PoincareLib 模块，必要源及对象均齐全。

范围仍限定为单 kink 的上述法向图类；一般有限 kink 的实际计数、任意环境扰动不变性、孩子首选经线与父 Kirby 零标架比较、相对 Casson 标准性及原题最终同胚仍待完成。完整原题未完成，未提交。

## 此前完成：实际四交点、零符号计数与完整边界扭转

[法向截面](Poincare4D/NormalSectionConstruction.lean)现在是实际有界连续函数：在整个两孔邻域保持原法向参数，在整个外边界给出指定旋转。[精确零集](Poincare4D/SectionZeros.lean)证明它只有两个指定零点，并在真实邻域中等于显式多项式。

[修正后的推离](Poincare4D/CorrectedPlumbingPushOff.lean)与原核心盘的全部交点恰为四个不同商点。[实际局部坐标](Poincare4D/CorrectedOutsideGerms.lean)在整个源邻域内读取真实图册，导数来自实际截面；两个原交点的符号为 plumbing 符号，两个新增交点的符号与其相反。

[图册转换](Poincare4D/PlumbingOrientationTransitions.lean)证明所有实际重叠的仿射转换行列式为正；[导数运输](Poincare4D/PlumbingFrameTransport.lean)进一步证明实际复合坐标映射的标架符号保持。[有限计数](Poincare4D/CorrectedSignedCount.lean)在完整实际交点集合上逐点求和，结果为零，所有四处导数标架均非退化。

[完整边界公式](Poincare4D/CorrectedBoundaryTwist.lean)把同一真实推离的整个外实心环面参数映射识别为整数扭转，并独立算出实际边界法向环路的绕数。对于这个具体构造，修正前后符号计数之差等于该绕数。尚未把这个具体等式推广成任意允许扰动下的相对交数不变性，也未识别孩子或父生成圆的 preferred framing。

14 份新源码、239 项公开声明经作者和独立完整源码复核后合入，原 358 份证明体保持不变。统一核验通过：372 本地模块、41 参考依赖、4866 jobs、6421 项公理查询；452 项记录哈希保持不变，仅标准三公理，无 `sorry`。[集成记录](../../research/build435stable/corrected-normal-section-integration.json)。完整原题仍未完成，也未提交。

当时单独探测了参考库的局部度数不变性与导数符号比较定理；两终端模块及其必要依赖已在同一 Lean 4.35.0 环境单独构建通过，三个接口的传递公理查询仅标准三公理，并通过与当前实际推离模块同时导入的兼容检查。该次探测仅认证接口可用；本模型的相对不变性消费者现已在上述最新批次完成。见[实际探测记录](../../research/relative_normal_index_probe/evidence/verification.json)。

## 此前完成：真实推离交点、局部符号和法向绕数

[全局法向推离](Poincare4D/GlobalPlumbingPushOff.lean)已在原来的闭片覆盖上构造真实连续映射族，证明零参数严格等于原核心盘、边界严格保持原外标记的法向参数。对于闭法向盘中的任意非零参数，已穷尽全部商空间相等情形：推离与原盘恰有两个不同交点，分别位于两孔中心与对面孔中的显式位移点；不存在额外外部或接缝交点。

[真实局部坐标和导数](Poincare4D/GlobalPushOffCoordinates.lean)把整个源开盘的映射与真正开放的环境坐标联系起来。结合[实际仿射导数](Poincare4D/PlumbingPushOffLocalSigns.lean)，两个交点的有序导数均非退化，其行列式均等于 plumbing 符号，和为该符号的两倍。这是实际交点在共同物理坐标下的计算，尚未证明全局相对交数的不变性。

[法向绕数](Poincare4D/PuncturedNormalWinding.lean)给出删去零点的法向盘的显式极坐标同胚，使用 Mathlib 原生绕数和连续提升，证明实际整数扭转的法向轨迹绕数恰为该整数；已逐点接到实际外环面扭转。它尚未把乘积法向坐标识别为 preferred zero。

另外，[保护后的显式管](Poincare4D/ExplicitProtectedTube.lean)及[实际有限生成圆管](Poincare4D/ExplicitFiniteGeneratorTubes.lean)保留整个法向盘的 Re/Im 公式，已证明闭嵌入、分量互不相交、完整物理边界、内部开嵌入及避开整个保留外领圈。中心圆严格等于原生成圆；尚未证明新旧整管的标架比较，未更改冻结的旧附着模型。

9 份源码、169 项公开声明均通过作者和独立完整源码复核后合入。当时统一验证：358 本地模块、41 参考依赖、4852 jobs、6182 项公理查询，438 项核验哈希不变，仅标准三公理，无 `sorry`。[集成证据](../../research/build435stable/actual-push-off-and-normal-winding-integration.json)。完整原题仍未完成，也未提交。

上述新批次已证明实际图册的正定向相容及该具体扰动的边界绕数关系；一般相对交数不变性和父生成圆的标准 Kirby 标架比较仍待完成。不能用孩子外边界的修正整数替代父生成圆的标架识别，详见[原文和接口审计](../../research/framing_invariant_audit/REPORT.md)。

## 此前完成：显式法向坐标与整数扭转

[显式管状邻域](Poincare4D/ExplicitPeriodicTube.lean)只选择半径，映射本身直接由完整周期参数族的 Re/Im 法向坐标定义。已证明整个闭盘管的闭嵌入、内部开嵌入、精确中心圆，以及非零恒定法向推离避开中心圆。

[实际外环面整数扭转](Poincare4D/FiniteOuterTorusTwist.lean)直接复用参考库 `closedSolidTorusTwist`，通过真实盘与圆坐标运输，证明完整法向旋转公式、正 2π 方向、中心与边界保持、负整数逆和组合加法。这两项没有计算 preferred framing，也没有把新管与旧选择的管认作标架保持同位。[规格缺口审计](../../research/preferred_framing_audit/REPORT.md)解释了为什么原有中心圆与嵌入规格不足以判断标架。

两源、54 项公开声明查询获作者和独立复核后合入。[集成记录](../../research/build435stable/explicit-tube-and-outer-twist-integration.json)。当时整体验证为 349 本地模块、41 参考依赖、4842 jobs、6013 项指定公理查询；429 项核验哈希不变。完整原题仍未完成。

## 此前完成：实际无限分支塔的单连通性

[完整阶段循环消灭与无限极限](Poincare4D/WholeStageKill.lean)已证明：每个实际阶段的基本群在下一阶段消灭，实际无限分支塔单连通。最终 `simplyConnectedSpace_limit (T : LevelTree)` 只有原始树数据参数，没有增加循环消灭、连通前沿或标架假设。

证明使用[真实有限家族附着](Poincare4D/FiniteAdjunctionGroupGeneration.lean)的 Van Kampen 结果进行阶段归纳，再用精确保留基点的紧循环分解把零伦传到极限。每个父区与孩子区的整个交叠已由真实坐标证明道路连通；空孩子层和零 kink 数均包含在内。

本批 6 源、35 项新增查询全部获作者与独立完整源码复核后合入。统一核验通过 347 本地模块、41 参考依赖、4828 jobs、5959 项指定公理查询；427 项记录哈希不变。[集成证据](../../research/build435stable/actual-branching-simple-connectivity-integration.json)、[无限塔独立复核](../../research/branching_whole_stage_kill_peer_review/REPORT.md)、[实际附着独立复核](../../research/finite_adjunction_group_generation_consumers_peer_review/REPORT.md)。

这个结果没有给出整个阶段映射的零伦、更高同伦群消灭、preferred framing、相对 Casson 标准性、原流形中的环境实现或原题最终同胚。

## 此前完成：实际开覆盖与基本群粘合基础

[高度开覆盖](Poincare4D/SpanHeightCover.lean)在真实双映射柱上构造父区与孩子区、实际回缩和联合同伦；[中段坐标](Poincare4D/SpanMiddleCoordinates.lean)证明其整个交叠同胚于附着迹乘开区间。[分量开集](Poincare4D/IndexedSpanStars.lean)进一步把孩子区分解为两两不交的真实开放分量，避免假设整个孩子并集连通。

[基本群粘合](Poincare4D/FiniteStarLoopTriviality.lean)从真实 Van Kampen 推出有限星形开覆盖上的循环映射消灭定理，包含零孩子的情形。7 源、124 项公开声明查询已获作者与独立完整源码复核，合入后统一编译通过：341 本地模块、41 参考依赖、4822 jobs、5924 项查询，421 项核验哈希不变。[集成记录](../../research/build435stable/span-open-cover-and-loop-generation-integration.json)。

每个孩子与父区的交叠、实际普通附着消费者、完整阶段归纳及无限塔单连通性现已在上述最新批次合入。原题仍未完成。

## 此前完成：圆圈附着模型、前沿填充与完整阶段分解

[圆迹化简](Poincare4D/FiniteTraceCircleReduction.lean)通过实际圆投影、零截面与保纤维的法向盘同伦，把已正规化的完整实心环面附着迹化为逐分量圆圈附着迹。两次真正的联合商下降构造逆同伦，原孩子、父空间及映射柱时间坐标保持规定的精确公式；没有假设任意同伦等价都能直接穿过普通商空间。

[阶段道路连通性](Poincare4D/StagePathConnected.lean)由实际有限附着递归导出。[前沿填充](Poincare4D/FrontierBlockNullity.lean)把真实单父块附着模型映射入实际后继阶段，得到每个完整前沿块在下一步零伦及其基本群映射为零；只在第零步用真实根块同胚推出整个阶段映射零伦。

[完整阶段分解](Poincare4D/WholeStageFactor.lean)进一步把进入无限分支塔的任意紧源连续映射分解到一个完整有限阶段，证明实际极限道路连通，并精确保留基点地提升每条循环。没有假设前沿并集或删除附着迹后的开放阶段道路连通。

这三项增量共 5 源、65 项公开声明查询，经作者与独立全源复核后合入；对应[圆迹及前沿集成](../../research/build435stable/circle-trace-and-frontier-nullity-integration.json)、[完整阶段集成](../../research/build435stable/whole-branching-stage-factor-integration.json)及[独立圆迹复核](../../research/finite_trace_circle_reduction_peer_review/REPORT.md)、[前沿复核](../../research/branching_tower_connectivity_peer_review/REPORT.md)、[阶段分解复核](../../research/branching_limit_connectivity_peer_review/REPORT.md)。统一核验实际通过 334 本地模块、41 参考依赖、4814 jobs、5800 次公理查询；414 项记录哈希不变。

开放覆盖基本群粘合、整个阶段循环消灭及无限塔单连通性现已在上述最新批次完成。preferred framing、环境插入、相对 Casson 标准性和最终原题识别仍未完成。

## 此前完成：完整附着同伦与真实无限分支塔

[整体附着模型](Poincare4D/FiniteAttachmentNormalization.lean)将真实普通有限附着与明确的双映射柱同伦模型比较：孩子侧为保留索引的逐分量常值，父侧为指定正向 pinched 圈。父、子两侧同伦都定义在整个附着实心环面上，并联合连续。正反向公式明确保留实际父空间投影、包含映射及孩子领圈吸收。

[无限分支塔](Poincare4D/InfiniteBranchingTower.lean)使用真实开放阶段的商拓扑，证明完整紧阶段闭嵌入、递增覆盖、每个紧集落入一个完整阶段，以及原完整阶段族的最终拓扑。[边界](Poincare4D/InfiniteBranchingBoundary.lean)保留根部完整附着实心环面和叶节点，精确识别 gluing 后保留的物理边界；整个极限具有相容 H4 图册，内部补集具有真实 E4 局部图册，并导出第二可数性。

本批 8 源、122 项新声明查询均经作者和独立完整源码及语义复核后合入；原 321 份证明源码未改。[集成记录](../../research/build435stable/trace-normalization-and-infinite-branching-integration.json)与统一核验实际通过 329 本地模块、41 参考依赖、4809 jobs、5735 次公理查询；409 项记录哈希不变。复核分别见[孩子同伦](../../research/finite_child_trace_homotopy_peer_review/REPORT.md)、[父同伦](../../research/finite_parent_trace_homotopy_peer_review/REPORT.md)、[整体模型](../../research/finite_attachment_normalization_peer_review/REPORT.md)、[无限分支塔](../../research/infinite_branching_tower_peer_review/REPORT.md)。

这些结果尚未给出一般分支极限的单连通性、preferred framing、相对 Casson 标准性或最终原题识别。无限分支流形模型不能当作与标准 Casson 柄附着对已同胚。

最新已交付的[交接包](../../exports/poincare4d-handoff-20261016-201540.zip)保持不变：其中是交付时的 321 模块主工程及 7 份当时未集成的增量，含 Claude 接手说明；本轮集成与新增整体模型没有写回旧 ZIP。

## 此前完成：实际有限分支塔图册与父块替换

[分支塔](Poincare4D/BranchingTower.lean)从层宽、每顶点 kink 数和符号、后继顶点与端口的对应关系递归构造真实商空间；紧致性、Hausdorff 性、完整前沿及阶段间闭嵌入均由证明得到。新附着的完整轨迹避开整个旧阶段，空后继给出实际同胚。

[前沿开区域](Poincare4D/FrontierOpen.lean)、真实逐父块商模型及
[字面物理边界](Poincare4D/BranchingBoundary.lean)进一步给出每个有限阶段的
[完整 H4 图册](Poincare4D/BranchingAtlas.lean)。图册覆盖所有真实商点，识别递归保留边界为 Mathlib 流形边界，并导出 C0 流形、第二可数性和边界闭性。叶节点和空层均包含在内；没有把图册或边界识别作为树的数据字段。

[同伦附着](Poincare4D/HomotopicParentAttachment.lean)用真实联合回折收缩和两次商下降，构造附着映射同伦对应的 Span 同伦等价，两个逆同伦固定原孩子与整个父空间。
[实际父块替换](Poincare4D/FiniteKinkParentReplacement.lean)消费实际父块到核心、核心到轴图的两次强变形回缩和 pinched interval 同胚，得到整个普通有限附着的具体同伦模型。孩子点公式精确包含真实领圈吸收，不声称未吸收的普通领圈逐点不动。

本批 13 源、240 项新增声明查询经独立完整源码编译与语义复核后合入；原 308 份证明体保持不变。见
[分支图册复核](../../research/finite_branching_stage_atlas_peer_review/REPORT.md)、
[联合同伦复核](../../research/homotopic_parent_attachment_peer_review/REPORT.md)、
[实际父块替换复核](../../research/finite_parent_replacement_peer_review/REPORT.md)及
[集成记录](../../research/build435stable/branching-stages-and-parent-transports-integration.json)。
统一构建通过 321 本地模块、41 参考依赖、4801 jobs、5613 次指定公理查询；401 项记录哈希均不变。
该批之后一般无限分支塔的拓扑与图册已在上述最新结果中完成；所需零标架、受控环境插入和最终 Freedman 识别仍未完成。


## 此前完成：实际一般有限附着的完整流形图册与保留边界

[完整图册](Poincare4D/FiniteAttachmentAtlas.lean)已为任意有限父块、各自具有
独立有限 kink 数和符号的孩子构造边界相容 H4 图册。所有真实商点都由孩子离迹区、
父块离迹区或完整附着轨迹覆盖；包含正常盘边缘及零父分支、零孩子计数。

证明先在父块真实向内领圈中缩放开放横向坐标，保留孩子完整法向盘，构造两侧共同
开放商空间；再通过已证明的实际单次附着模型运输图册。
[保留边界](Poincare4D/FiniteAttachmentBoundary.lean)独立定义为原物理边界删去
附着轨迹的严格法向盘内部，证明整个商映射的完整原像与共同坐标下的精确对应，
最后识别为所构造图册下 Mathlib 的流形边界，并得到内部补集、闭性、C0 流形及第二可数性。
没有把图册、全点覆盖或待证边界等式作为前提。

6 源、144 项公开声明经[独立全源和语义复核](../../research/finite_kink_attachment_atlas_peer_review/REPORT.md)
后合入，原 302 份证明源码不变；
[整合记录](../../research/build435stable/finite-kink-attachment-atlas-integration.json)
与统一核验实际通过 308 本地模块、41 参考依赖、4788 jobs、5373 次指定公理查询。
本批结果属于一般有限单层附着；完整递归有限分支塔的图册现见上述最新结果。
所需零标架、受控环境插入或 Casson 标准性与完整原题端点仍未完成。

## 此前完成：有限附着的开分支、道路连通性与真实领圈吸收

[开分支与全点分类](Poincare4D/FiniteAttachmentOffTrace.lean)证明每个实际孩子的离迹部分
及父块离迹部分都是开嵌入，并通过完整商代表分类覆盖所有剩余粘合点。
[实际路径](Poincare4D/FiniteKinkAttachmentPaths.lean)从真实区间商同伦型构造各块道路，
再经实际外标记将每个孩子分别连接到父块，得到整个有限附着空间道路连通。

[外领圈](Poincare4D/FiniteChildOuterCollar.lean)具有明确半径坐标 R−t，
初始开条带像严格等于实际商空间的外侧开带。
[单块吸收](Poincare4D/FiniteChildCollarAbsorption.lean)与
[整个依赖族吸收](Poincare4D/FiniteChildrenCollarAbsorption.lean)构造真实映射柱同胚，
自由端严格对应完整外标记；[附着比较](Poincare4D/FiniteChildrenCylinderComparison.lean)
在此基础上将整个普通附着与映射柱附着同胚，并逐点固定父块。
没有把不连通的孩子并集当作整个附着的同伦型。

6 源、75 项公开声明经作者及独立全源与语义复核后合入，原 296 份证明源码不变；
[整合记录](../../research/build435stable/finite-attachment-paths-and-collars-integration.json)
对应统一通过 302 本地模块、41 参考依赖、4782 jobs、5229 次指定公理查询。
这些结果支持下一步有限分支塔与同伦型计算，未计算一般附着目标的新基本群，亦未证明
所需零标架、Casson 标准性或最终原题端点。

## 此前完成：一般有限附着后整个父块包含映射零伦

[基本群映射](Poincare4D/FiniteKinkChildrenKills.lean)先由实际子核心盘填充与
已证明的正向基点自由生成元，推出父块诱导的整个基本群同态为零。
[整体零伦](Poincare4D/FiniteKinkChildrenNullhomotopy.lean)进一步证明整个实际父块
包含映射零伦，父块和各孩子的 kink 数均可独立取任意自然数，包含零。

整体证明逐条收缩完整区间商上的核心圈，核对固定端点、所有桥段及两端尾部，
再经实际商映射下降为联合连续同伦；末态通过具有完整纤维判据的实轴压缩映射
分解到真实可缩像，从而得到全空间收缩。没有从基本群映射为零直接推断整个映射零伦。

6 源、67 项公开声明经作者与独立完整源码检查、语义审阅后合入；
原 290 份证明源码不变，新证明体仅调整必要导入。见
[群映射独立报告](../../research/finite_kink_children_kills_peer_review/REPORT.md)、
[整体零伦独立报告](../../research/finite_pinched_nullity_peer_review/REPORT.md)与
[整合记录](../../research/build435stable/finite-kink-children-whole-nullity-integration.json)。
统一构建通过 296 本地模块、41 参考依赖、4776 jobs、5154 次指定公理查询。
该结论不推出附着目标单连通或可缩；其完整流形图册、所需零标架与 Freedman 最终识别
仍是单独的证明义务。已交付的 ZIP 保持原样，记录的是此前 290 模块加 6 个独立增量。

## 此前完成：任意有限 kink 数的实际基本群与正向基点生成元

[实际递归](Poincare4D/FinitePinchedRecursion.lean)从已证明的饱和开覆盖、
真实可缩交集及两侧同伦型应用 van Kampen，得到整个有限 kink 空间的
`FreeGroup (Fin n)` 基本群同构。n=0 使用真实无识别区间的收缩，所有基点变化均保留实际路径。

[基点回路](Poincare4D/FinitePinchedGenerators.lean)和
[正向核心圆](Poincare4D/FinitePositiveGenerators.lean)进一步证明每个自由
生成元精确等于“实际连接路径—指定正向核心圈—逆连接路径”的基点回路类。
完整圈映射的参数和方向都与实际核心盘一致，没有把自由同伦当作基点等式。

3 源、66 项公开声明经[独立全源复核](../../research/finite_kink_fundamental_group_recursion_peer_review/REPORT.md)
后合入，原 287 份证明源码不变；
[整合记录](../../research/build435stable/finite-kink-fundamental-group-recursion-integration.json)
对应统一通过 290 本地模块、41 参考依赖、4770 jobs、5087 项公理查询。
实际一般有限附着的父群同态消灭（1 源/5 项）与整个父块包含映射零伦（5 源/62 项）
现已按上列最新批次完成独立复核与统一集成。这些结果仍不提供所需零标架、
一般分支塔的完整几何或最终 Freedman 识别。

## 此前完成：各子块具有独立有限 kink 数的实际附着

[实际外标记坐标](Poincare4D/FiniteOuterCoordinates.lean)为每个孩子的
真实外半径构造角坐标和完整法向盘坐标，并把实际核心盘参数化为标准闭二胞腔，证明整个
边界严格等于外标记零截面。[依赖族附着](Poincare4D/FiniteKinkMarkedAttachment.lean)
使用真实的 Σ 子块和 Σ 轨迹，保留每个孩子各自的 kink 数和独立符号。

[实际有限附着](Poincare4D/FiniteKinkChildrenAttachment.lean)沿父块每条
实际不交生成管接入一个孩子，证明商拓扑下的紧 Hausdorff、父子闭嵌入和各孩子不交。
每个真实子块核心盘的整个边界恰为被附着的管中心圈，从而每条指定核心圈在新空间中零伦。
父块 kink 数和每个孩子 kink 数均允许为零；没有以流形、标架或同伦结论作为构造输入。

3 源、55 项公开声明经[独立全文与全源复核](../../research/finite_kink_children_attachment_peer_review/REPORT.md)
后并入主工程，原 284 份证明源码不变，见
[整合记录](../../research/build435stable/finite-kink-variable-children-integration.json)。
统一通过 287 本地模块、41 参考依赖、4767 jobs、5021 项公理查询。
这一批不声称整个一般父块零伦、新空间单连通、附着空间图册或所需零标架；这些工作及
受控环境插入、最终 Freedman 识别仍待完成。

## 此前完成：任意有限生成管、正向核心圈同伦与双子块整体零伦

任意有限 kink 数的实际不交边界管已全部构造，包含完整闭乘积、实际边界中的开放内部，
以及管中心圈到指定实轴核心圈的正向自由同伦。有限区间商的真实开覆盖、两侧同伦型与
自由群后继代数也已并入；这一批中间引理尚不包含任意有限基本群的最终递归同构。

双子块的实际核心盘填充现已进一步给出整个父块包含映射的零伦。
证明通过完整两对点区间商上的固定端点路径收缩、逐时间商相容及剩余桥区间收缩完成，
没有将“基本群映射为零”直接当作整个映射零伦。

17 源经独立全文审阅、fresh 整文件编译与全部公开声明公理检查后合入。
独立审计补查了原作者扫描因前导空格漏计的两条公开引理，因此新增查询是 243 项；
原 267 份主证明源码保持不变，新证明体只迁移必要导入。
[整合记录](../../research/build435stable/finite-tubes-and-whole-parent-nullity-integration.json)
和统一核验实际通过 284 本地模块、41 参考依赖、4764 jobs、4966 项公理查询。

另有 `research/finite_kink_children_attachment/` 的 3 源/55 项作者检查通过：
每个孩子可具有不同有限 kink 数和符号，实际外标记坐标、真实商附着、紧 Hausdorff、
父子闭嵌入及每条核心圈填充均已证明；这批现已按上列最新进展完成独立复核和集成。
一般分支塔、preferred zero framing、受控环境插入与最终 Freedman 识别仍未完成。

## 此前完成：真实双子块附着及父块基本群同态消灭

[双子块附着](Poincare4D/TwoKinkChildrenAttachment.lean)沿父块
两条实际互不相交的生成管，同时接入两个独立符号的真实单 kink 子块。
附着保留真实商拓扑，紧 Hausdorff 及父、子分支的闭嵌入均由证明导出。
两个实际子块核心盘给出完整边界公式，分别填掉被附着的中心圈。
[父块基本群同态](Poincare4D/TwoKinkChildrenKills.lean)再由
已证明的实际基点自由生成元，推出父块包含映射诱导的整个基本群同态为零。

两源、26 项声明均通过[独立全源复核](../../research/two_kink_actual_children_peer_review/REPORT.md)，
原 265 份证明源码不变，新证明体仅迁移导入；
[整合记录](../../research/build435stable/two-kink-actual-children-integration.json)
及统一核验实际通过 267 本地模块、41 最小参考依赖、4723 项公理查询。
该批次不声称新空间单连通、不计算其基本群；整个父块映射零伦已由上列最新批次补齐。
附着空间图册和所需零标架仍未完成，原题完整端点仍未完成。

## 此前完成：任意有限双点的实际核心、整体同伦型及基点管生成元

[有限核心盘](Poincare4D/FiniteKinkCore.lean)由同一盘上的
2n+1 个实际闭片粘合，外边界严格等于原外标记的零截面；
[完整纤维判据](Poincare4D/FiniteKinkCoreFibers.lean)证明恰有
n 对不同内部中心被识别，不同双点的像不相交，其余点单射，包含 n=0。
[整体实际回缩](Poincare4D/FiniteKinkRetraction.lean)在全部
2n 个端口逐时间相容；[完整核心像](Poincare4D/FiniteKinkCoreRange.lean)
精确识别回缩目标为该核心盘的实际像，且全程固定其每个点。

[核心实轴回缩](Poincare4D/FiniteKinkCoreGraph.lean)和
[区间商同胚](Poincare4D/FiniteKinkIntervalQuotient.lean)进一步
给出恰好识别 n 对指定中心的实际区间商；n=0 时明确退化为无识别的区间。
[整个空间的同伦型](Poincare4D/FiniteKinkHomotopyType.lean)
组合两段构造，逆映射在每个代表上严格等于实际核心盘的实轴参数。

[实际基点管生成元](Poincare4D/BasedTubeGenerators.lean)
另保留自由同伦中真实移动的基点轨迹，修正进入管中心的桥路径，再证明两条
基点管中心回路精确对应双 kink 基本群的两个自由生成元。

这 8 源、138 项声明经独立完整源码检查后并入：
[有限核心](../../research/finite_kink_core_peer_review/REPORT.md)、
[核心图与区间商](../../research/finite_kink_core_graph_peer_review/REPORT.md)、
[整体回缩与组合](../../research/finite_kink_retraction_peer_review/REPORT.md)、
[基点管生成元](../../research/two_kink_based_tube_generators_peer_review/REPORT.md)。
原 257 份证明源码不变，新证明体仅迁移必要导入，见
[整合记录](../../research/build435stable/finite-kink-core-and-based-tubes-integration.json)。
全部 265 本地模块和 41 个最小参考依赖已统一编译，4697 项公理查询通过。
一般有限基本群的指定自由基、任意分支塔的标架、受控环境插入和最终
Freedman 识别仍未完成；同伦型结论不代替正则邻域或同胚识别。

## 此前完成：实际基本群、任意有限图册与边界、管中心圈同伦

[实际基本群](Poincare4D/TwoKinkFundamentalGroup.lean)证明整个
真实双 kink 空间的基本群同构于 `FreeGroup Bool`；
[实际生成回路](Poincare4D/TwoKinkGeneratorLoops.lean)逐条识别
自由生成元与明确的桥—核心圈—反向桥回路。开覆盖、交集可缩、两侧圆同伦
等价和正向圈的整数指数均由实际坐标证明，复用参考库 van Kampen 与圆基本群。

[任意有限图册](Poincare4D/FiniteKinkAtlas.lean)覆盖真实 n 块
局部 plumbing 的整个商空间；[相容边界图册](Poincare4D/FiniteKinkBoundaryAtlas.lean)
在每张图的整个定义域识别显式物理边界与法坐标零集，并识别 Mathlib 边界和
内部。两者均包括 n=0、全部接缝和外角点；不要求额外流形或边界识别假设。

[管中心圈同伦](Poincare4D/TubeGeneratorHomotopy.lean)证明两条
实际边界管的中心圈正向自由同伦于指定核心圈，包含所有符号选择及两段的
接点。自由同伦中的基点可以移动；其基点路径修正已由上列新批次补齐。

新增 19 源、273 项声明均经作者及独立完整源码检查：
[基本群](../../research/two_kink_fundamental_group_peer_review/REPORT.md)、
[有限图册](../../research/finite_kink_atlas_peer_review/REPORT.md)、
[有限边界](../../research/finite_kink_boundary_peer_review/REPORT.md)、
[管中心圈](../../research/two_kink_tube_generators_peer_review/REPORT.md)。
原 238 份证明源码不变，新证明体除必要导入迁移外逐字节相同，见
[整合记录](../../research/build435stable/finite-kink-atlas-and-generators-integration.json)。
统一检查实际通过 257 本地模块、41 最小参考依赖和 4559 项公理查询；实际
参考导入闭包为 512 个 qinz 模块。一般有限核心已由后续补齐；分支塔、所需零标架、
受控环境插入及 Freedman 识别仍待完成，原题端点尚未给出。

## 版本和复现

- Lean：4.35.0，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。
- Mathlib：官方 v4.35.0，commit `56a005855ea17e0b0958f73ec801ae140b0a1679`。
- 参考库基线：`fd2f07fba4c6c102ba626c59153ad98da8f0d442`，隔离副本在
  `../differential-geometry`。正式版适配差异见
  [完整补丁](../../research/build435stable/ported-reference.patch)。
- 依赖由 `lake-manifest.json` 固定，`autoImplicit=false`。

在整个工作目录的根目录运行：

```sh
python3 research/build435stable/verify-current.py
```

或在本目录运行：

```sh
export PATH="$PWD/../../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH"
lake build
lake env lean -DautoImplicit=false ../../research/build435stable/AxiomAudit.lean
```

本机已经解析全部官方精确依赖，并获取本工程所需的 Mathlib 缓存。新环境
需要先安装同版工具链并取得固定依赖；缓存下载可使用 Mathlib 官方文档化
的 `MATHLIB_CACHE_DEBUG_USE_LEGACY=1` 回退，原公共端点在本次网络环境停滞。
没有复用 rc3 的已编译产物，也没有认证整个参考库。

## 验证证据和范围

[统一核验记录](../../research/build435stable/main-verification.json)包含实际
命令、退出码、Lean/Mathlib 版本、本地、新增参考依赖及已修改参考源码的哈希、原参考库
干净状态。构建保留 733 条模块系统迁移提示及 6 条旧名称弃用提示，无错误；
公理查询没有警告。完整日志在
[构建](../../research/build435stable/main-build.log)与
[公理检查](../../research/build435stable/main-axioms.log)。

[任意有限端口](Poincare4D/FiniteKinkPorts.lean)、
[真实局部块商](Poincare4D/FiniteKinkQuotient.lean)和
[完整商代表](Poincare4D/FiniteKinkRepresentatives.lean)已完成：对任意 n 自行
构造显式分离的 2n 个端口，接入 n 块 signed local plumbing，证明紧 Hausdorff、
各实际闭嵌入、保护外标记的开邻域、任意子集完整商前像，并给出 n=0 的真实
盘束同胚。没有分离或嵌入结论作为输入；一般有限图册尚不在这三源结论内。

[局部端口交换](Poincare4D/LocalPlumbingPortSwap.lean)在实际局部商上构造
保持完整环面参数的自同胚。
[两条真实边界乘积管](Poincare4D/TwoKinkGeneratorTubes.lean)经真实平面压缩、
共同开商及紧核心缩管得到，各为闭嵌入且整个像不交。
[完整边界证明](Poincare4D/TubeBoundary.lean)包含横截圆盘边缘；
[开管内部](Poincare4D/TubeBoundaryInterior.lean)是实际物理边界的开嵌入。
[核心两段读数](Poincare4D/TubeCoreCoordinates.lean)逐段逐时间成立。
[循环自由积同构](Poincare4D/CyclicFreeProduct.lean)由实际泛性质构造，精确保持
每个指定生成元，不从此单独推断空间基本群。

本批 13 源、230 项声明经过独立复核：
[有限商](../../research/finite_kink_ports_peer_review/REPORT.md)、
[局部交换](../../research/local_plumbing_port_swap_peer_review/REPORT.md)、
[边界管](../../research/two_kink_generator_tubes_peer_review/REPORT.md)、
[代数](../../research/cyclic_free_product_peer_review/REPORT.md)。原 225 份证明源码
不变，新增证明体只迁移必要导入，见
[整合记录](../../research/build435stable/finite-kink-and-tubes-integration.json)。
管投影同伦与实际核心自由基已由上列新批次补齐；preferred zero framing 和
最终识别仍待完成。

[实际双扭结完整图册](Poincare4D/TwoKinkAtlas.lean)与
[物理边界相容图册](Poincare4D/TwoKinkBoundaryAtlas.lean)已构造，覆盖全部
商代表、四个接缝和外角点。每张图的整个定义域中，normal=0 与显式物理
边界精确等价，并识别 Mathlib 的流形边界和内部。
[整体强变形回缩](Poincare4D/TwoKinkRetraction.lean)全程固定真实核心盘像；
[区间商同胚](Poincare4D/TwoKinkIntervalQuotient.lean)与核心回缩给出明确的
两对点识别区间商，[整体同伦型](Poincare4D/TwoKinkHomotopyType.lean)的逆映射
逐代表等于真实核心盘映射。[两条实际核心圆](Poincare4D/TwoKinkCoreCircles.lean)
各为闭嵌入且整个像不交，未从此直接宣称自由基本群基。

本批 16 源、227 查询均有完整源码独立审计：
[整体回缩](../../research/two_kink_retraction_peer_review/REPORT.md)、
[核心图商](../../research/two_kink_core_graph_peer_review/REPORT.md)、
[图册](../../research/two_kink_atlas_peer_review/REPORT.md)、
[边界](../../research/two_kink_boundary_peer_review/REPORT.md)、
[两圆](../../research/two_kink_core_circles_peer_review/REPORT.md)、
[组合](../../research/two_kink_homotopy_peer_review/REPORT.md)。原 209 份证明源码
不变，新增证明体除必要导入外逐字节相同，见
[整合记录](../../research/build435stable/two-kink-topology-integration.json)。
边界乘积管与实际秩二自由基已由后续构造补齐；所需零标架、受控环境插入和
Casson 相对标准性仍待完成，未声称原题端点。

[真实双扭结核心盘](Poincare4D/TwoKinkCore.lean)及
[完整双纤维判据](Poincare4D/TwoKinkCoreFibers.lean)已完成：同一闭盘中恰好
两对不同内部中心被识别，两个双点像不同，全部其它点单射，外边界严格
保持外标记零截面。五闭片粘合与完整商纤维均有证明。两源、40 项声明经
[独立审计](../../research/two_kink_core_peer_review/REPORT.md)后合入，原 207 份
证明源码不变，见[整合记录](../../research/build435stable/two-kink-core-integration.json)。
整体 SDR 与秩二生成元已由后续补齐；零标架和原题识别仍待完成。

[真实无限线性商空间](Poincare4D/InfiniteLinearTower.lean)已构造，紧完整阶段
的闭嵌入、紧集共尾性和[原最终拓扑](Poincare4D/InfiniteLinearFinalTopology.lean)
均由证明导出。[所有有限层的物理边界](Poincare4D/FiniteTowerBoundary.lean)
与[无限实际边界](Poincare4D/InfiniteTowerBoundary.lean)有整张图相容性；
[开内部](Poincare4D/InfiniteTowerInterior.lean)具有真实 E⁴ 图册。
无限带边界商空间的全部紧源映射零伦与单连通性已证，未据此声称其开内部
可缩或同胚于 ℝ⁴，亦未识别为带正确标架的一般 Casson 柄。

[有限多块商](Poincare4D/FiniteMarkedAttachment.lean)和
[实际四端口双局部商](Poincare4D/TwoKinkQuotient.lean)另已构造：同一基盘的
四个不同孔分别接两块 signed local plumbing，导出紧 Hausdorff、各实际
闭嵌入和整个外标记开邻域保护。核心盘、秩二生成元、完整双扭结图册与
零标架尚不在本批结论内。11 模块、162 项声明均独立核验，原 196 份证明
源码不变，见[整合记录](../../research/build435stable/infinite-branch-two-kink-integration.json)。
[原文依赖审计](../../research/final_recognition_audit/REPORT.md)给出剩余真正
多分支、标架、环境插入、相对标准性和最终识别的准确范围。

[原题任意去点空间可缩](Poincare4D/PunctureContractibility.lean)现已完成：
假设仅为原题的 Hausdorff 拓扑四维图册及给定 M≃ₕS⁴。复用原参考库的实际
图册盘环带变形，将球面零伦传到闭球补集；[边界填充与实际回缩](Poincare4D/PunctureCoreRetraction.lean)
在整个原 M 上粘合，严格固定补集全部点。再由所有 S⁴ 到补集的映射零伦和
原同伦等价导出身份映射零伦，并传回去点空间。不需要额外 CW/ANR 或可缩性
假设。[独立复核](../../research/puncture_contractibility_peer_review/REPORT.md)
已检查整个构造；最终 ℝ⁴ 同胚识别仍待完成。

[实际一次附着的物理边界](Poincare4D/ActualAttachmentBoundaryAtlas.lean)也已
识别：每张实际 H⁴ 图的整个定义域中，normal=0 当且仅当属于两侧保留边界
的实际商像。完整商预像、边缘与内部零点均有验证，没有边界结构输入字段。
本批 14 模块、83 项查询独立审计后合入，原 182 份证明源码不变，见
[整合记录](../../research/build435stable/boundary-puncture-contractibility-integration.json)。

最新 [有限线性塔图册](Poincare4D/FiniteTowerAtlas.lean)对实际 `Stage sign n`
的所有有限层构造 H⁴ 图册、第二可数性及 C⁰ 带边界四维流形结构。
[最后子块开嵌入](Poincare4D/FiniteTowerOpenChild.lean)和
[共享开附着图册传输](Poincare4D/OpenAdjunctionAtlasTransfer.lean)提供真实归纳，
没有覆盖或流形结构字段；一般分支塔、框架和无限极限不在此结论中。

[可数坐标球覆盖](Poincare4D/CountableChartBallCover.lean)及
[从属单位分解](Poincare4D/NumerableChartBallCover.lean)为每个原题去点空间构造
局部有限的真实开可缩球、紧闭包、局部有限闭包族，以及紧支撑的分解权重。
[局部闭集延拓](Poincare4D/TopologicalChartExtension.lean)将单图中的映射实际
延拓至正规环境，并在任意指定目标开邻域中构造逐点局部延拓。
这些模块没有构造全局 CW 支配；可缩性已由上述实际回缩路线证明。此前 6 个模块、53 项新增查询
均经过独立检查，原 176 份证明源码不变，见
[整合清单](../../research/build435stable/finite-tower-numerable-extension-integration.json)。

此前 [全部正次同伦群](Poincare4D/GeneralPunctureHomotopy.lean)复用了用户指定
`frenzymath/PoincareConjecture@62db01af9388dc1d9b56b66d6674f4c09b2318a2`
的一般 Hurewicz 单射定理。仅将其 34 源闭包及一个真实坐标同胚兼容模块
纳入 `PoincareLib/`，保留原命名空间；来源、原通知和完整移植差异保存在
`third_party/PoincareLib/`。另从相同快照移植 6 份一般 CW 证明；核验脚本
递归扫描并固定全部 41 份源码，两份冻结清单的快照一致。Hurewicz 消费者
与冻结版字节相同。没有认证整个三维参考项目。

在原题精确假设下，任意去点空间、基点和所有 n≥1 的 πₙ 均平凡，所有正维
标准球面映射均零伦；系数和奇异同调与原对象定义相同，证明用强归纳，未加
CW 或全局可缩性前提。[局部坐标基础](Poincare4D/PunctureLocalPrerequisites.lean)
另构造真实预紧可缩开坐标球，并导出原流形及去点空间的度量化和可分性。
原去点空间的全局可缩性现已补齐，最终同胚识别仍未完成。

[CW 无限骨架拼接](Poincare4D/CWLimitPasting.lean)真正利用弱拓扑导出连续性，
[一般 CW 映射零伦](Poincare4D/CWNullHomotopy.lean)逐胞腔保持旧层与时间端点，
经无限拼接构造任意维 CW 源的完整同伦。
[原题消费者](Poincare4D/CWPunctureMaps.lean)证明任意真实 CW 源到原题任意
去点空间的映射零伦；尚未给该去点空间本身构造 CW 型或支配，不能据此收缩
其身份映射；上述直接回缩路线已经绕过该 CW 型缺口。没有有限维、全局连续性或完整同伦作为输入。

最新 [实际附着边缘邻域](Poincare4D/ActualEdgeNeighborhood.lean)为原 `Next`
的每个附着边缘点构造真实开邻域与四维边缘模型开子域的同胚。两侧完整附着
轨迹及所有商代表的预像均已核对；开嵌入与逆映射是证明结论。
[内部比较](Poincare4D/ActualInteriorNeighborhood.lean)覆盖附着盘内部（含零点），
[开分支](Poincare4D/ActualAttachmentOffTrace.lean)覆盖远离附着集的两侧。
[完整一次附着图册](Poincare4D/ActualAttachmentAtlas.lean)据此导出实际 `Next`
的 H⁴ 图册、第二可数性及 C⁰ 带边界流形结构，没有覆盖或结构作为输入。
有限线性塔的图册现已通过真实归纳完成；一般分支塔、所需框架和无限塔仍待完成。

第一批 10 个新本地模块、35 个最小参考模块及 296 项新增查询都有完整编译和
独立复核，原 157 份源码不变，见
[整合记录](../../research/build435stable/hurewicz-actual-edge-integration.json)。
第二批 9 个新本地模块、6 个最小参考模块及 119 项新增查询也均经过独立复核；
原 167 份证明源码不变，见
[本批整合记录](../../research/build435stable/cw-one-step-atlas-integration.json)。

此前完成 [实际完整边界图册](Poincare4D/CompactBoundaryAtlas.lean) 及
[边界相容的四维图册](Poincare4D/PlumbingBoundaryCompatibleAtlas.lean)：
整个实际 BoundarySpace 具有 E³ 图册；每张所选四维图的整个定义域上，
法向零点集恰好等于实际边界。`manifoldBoundary_eq` 与 `manifoldInterior_eq`
分别识别 Mathlib 的边界、内部与实际几何集合。

[四维附着边缘模型](Poincare4D/AttachmentEdgeHalfSpace.lean)还显式证明实际
部分边界附着商同胚于标准半空间，并识别未粘合的两面及进入内部的粘合面。
这使用已证明的商与局部紧因子乘积交换；与原 actual Next 的边缘局部坐标比较
现已完成，不能据此外推整个有限阶段或无限 Casson 柄。
配套 [附着内部模型](Poincare4D/AttachmentInteriorGluing.lean)证明实际两个闭半空间
沿完整边界的普通附着同胚于 E⁴。法向两侧取相反符号，三个切向坐标均为
笛卡尔坐标，包含法向盘中心；原实际 `Next` 的局部比较现已完成并用于完整图册。
此前一批合计新增 10 个模块、226 项公开声明，全部独立复核后统一验证；仅导入路径
迁移，记录见 [整合清单](../../research/build435stable/boundary-edge-integration.json)。

此前完成 [实际紧自拼接空间的完整半空间图册](Poincare4D/CompactPlumbingManifold.lean)：
`CompactPlumbingManifold.chartedSpace` 对实际商空间给出四维拓扑带边界结构，
`secondCountableSpace` 和 `isManifold_zero` 分别证明第二可数性及 C⁰ 相容性。
覆盖由实际商代表、内部图、全侧边界领圈、两种单面图和显式平方角点图
逐点导出，包含法向零点与基底半径 2 的接线，没有覆盖或流形结论作为前提。
这是单个实际紧块的拓扑结果，尚无正阶光滑性或框架结论。

前一批新增 12 个模块、306 项公开声明，均有独立检查。研究源码到本目录
仅调整导入路径，正文不变，记录见
[整合清单](../../research/build435stable/compact-atlas-integration.json)。

此前已经完成实际普通附着的子包含同伦等价：
`ActualAttachmentHomotopyType.childEquiv` 的正向映射精确为实际子块包含，
`coreCircleEquiv` 精确为新子块的实际生成圆。证明经过显式棱柱 HEP、保持标记
的相对同伦修正、真实双映射柱商下降与实际子领口吸收。

`FiniteActualPlumbingTower` 还递归构造实际线性有限紧附着塔，导出末子块
同伦等价和上一整层包含映射零伦，没有把这些结论作为输入。
后续仍须形式化一般分支塔的带边界四维结构、框架、所需无限塔和 Casson handle
相对标准性、原流形识别等步骤。最终验收对象始终是 [原题完整声明](../../problem.md)。
