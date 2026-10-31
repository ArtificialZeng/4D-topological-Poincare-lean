# 当前原始 cap 的规定标架：真实适用性与第一几何叶

此文件是源码核对记录，不是新 Lean 证明或原题完成声明。任务 CX-ACTUAL-PRESCRIBED-ZERO-BRIDGE-20261101，作者 /root/annular_normal_jet_isotopy；仅本目录可写，root 负责 Git。

当前最重要结论：旧 lens 零修复已经真证，但当前 T/hT/w 路线的 cap 由原始 generator 圆周 nullity 与 NativeImmersedCap 构造。当前原始 consumer 尚未供应旧 lens 修复所需的 TubeArcData / OpenTwoMatchedEdges / ProtectedGenericDisk 与当前 cap、独立 Γ 的同一规定标记识别。不能将它们改名相等，也不能把 chart-derived MarkedBoundaryFrame 当 Whitney 断言。

## 已有真实供应者

- ActualOriginalZeroPrescribedFraming.originalZeroPrescribedFramingTarget_holds：给定原 lens B、LiteralTheta、e/he、Dold，构造实际改盘并使该改盘的规定 quotient section 延拓；不是原当前 cap 不变下 integer=0。
- ActualOriginalSignedNormalizationAssembly.originalLevelCompatibleSignedNormalizationTarget_holds / originalLevelNativeSignedNormalizationTarget_holds：给定真实 lens B/e/he 与匹配 signed sphere geometry 后，已经供应 LiteralTheta 和 Dold；它们不是缺失 producer。
- ActualZeroCorrectionLedger.originalZeroLedgerTarget_holds：已经重建同一 Z.disk.beta 的实际 ledger、crossings、whole collar 与角点芽；不应误报旧 lens 改盘后 collar 全部缺失。
- ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds，source/OriginalIncomingOrientationMain.lean:10（在 actual_original_incoming_orientation_assembly）真实原始 T/hT/w-only 方向供应者。旧 actual_original_incoming_orientation 的 PARTIAL 报告不能覆盖此后继；当前 OriginalSameCapCanonicalReadyCore.lean:53 已实际消费此方向。
- ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget_holds：仅供应 actual transition、reading 与 extension_iff integer=0，不供应整数为零。
- ActualSameGNormalInverseComparison.actual_normal_inverse / actual_normal_reading：同一 Xi 的 actual normal block = 同一 transition 的逆，且 A(theta)1 = reading(theta)，没有零障碍结论。

## 当前路线准确边界

actualIncomingImmersedCapTarget_holds (IncomingImmersedCapCore.lean:27) 在相同 ieSet 里调用实际 incoming native cut nullity 和 NativeImmersedCap.immersedCap_holds。OriginalImmersionCapPairTarget.lean:75 的 OriginalCapReady 保留相同圆周 marked chart、cap/d0 与相对替换、真实自横截/有限 selfPairs/无三重点/实际 g 边界避交。它没有两个 Whitney 球面弧与其规定 section 的供应字段。

旧 originalRawGenericWhitneyFillingTarget 需要真实 TubeArcData A 以及连续 D 的 boundary=circleMap A.arcs.pair；得到的 lens homeomorphism 也不是把当前 cap 自由换参即可满足的全部几何。

普遍断言任意 MarkedBoundaryFrame 的 integer=0 不成立：在标准盘的环形 collar 上，保持零轴的真实法向图卡可用 (z,w)↦(z,(z/|z|)^k w) 扭转；这仍是环带上的光滑图卡，但对应 reading 绕数可以是 k。此为结构假设不足的数学诊断，尚非当前具体 ieMarkedChart 的 Lean 反例，也不判定当前具体整数是否为零。

有限模型 correction(sign)=-2*sum(if sign then -1 else 1)，已经有真实模型 normalIndex 定理。当前 cap 是否对应该 correction，必须由实际相对 push-off 的交点和原生导数符号证明，不能自由定义整数让等式成立。

## 正在收紧的第一叶

按 root 最新要求，优先核对当前 CLOSED SELF pair 识别：在同一实际物理 chart 下，小非零法向 push-off 与 ENTIRE cap 的交点是否恰为另一原始源足盘内的唯一实际点，导数横截是否已经供应。先攻这一实际局部交点叶；完整全局 Euler 等式不是本轮第一任务。下一份 LOCAL_PUSH_OFF_RAW.md 将给具体 scope/类型/物理参数和已供 supplier。

## 验证状态

已读旧成功 Main/Consumer/Audit 回执：lens ZeroPrescribed、ZeroLedger、OriginalLevelSigned、原始方向 assembly 及最新原始 round Main/Consumer 均 exit0，真实源与快照的绑定核查记录将保存于 evidence/SOURCE_PINS.json。没有运行新模型、没有重编旧全库、没有新数学 Lean 源码。原题未完成。

## SAME-G 后继已收紧

已核实 G.jets.rooms 自带 SAME Pcap 图卡与 whole-S preimage_exact。后继首选不再绕经 Qself 图卡；详见 SAME_G_PUSH_OFF_RAW.md。真实左推的唯一交点参数是 u=-A_Lδ、z=y+B_Lδ，右推对称；native 商读数在左推交点取 R.B 的逆。方向 factor 与规定 Γ 的边界仍须诚实保留。

## 源绑定核对结果

`evidence/SOURCE_PINS.json` 记录 38 个实际源路径与 SHA256、11 个既有 Main/Consumer/Audit 回执。11 个均 exit0，当前源码/成功快照/对象/日志字节全部与回执一致。本轮不重编。历史 OriginalLevelSignedCore-001 日志有 6 个 tactic suggestion warning，未把它伪报为零警告；其源绑定和编译仍成功，其余所选日志零警告。此为旧日志观察，不是新数学/认证故障。
