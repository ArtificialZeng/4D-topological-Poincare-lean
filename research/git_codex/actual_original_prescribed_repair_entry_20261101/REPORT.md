# 原始 prescribed 修复入口：SOURCE-ONLY 有界检查

任务 CX-ORIGINAL-PRESCRIBED-REPAIR-ENTRY-20261101，作者 `/root/review_unit_whole_cut_20261031`。本轮没有新证明、编译、提交、模型或数学源码修改；已接受的 31 模块、自己 authored 整数包和现在进行的 variable Euler/物理同伦不重审。旧冻结不动，原题 UNPROVED。

## 实质结论

**旧 all-integer 修复是真正有用的模型和原生插入技术，但不能直接以当前 OriginalCapReady/cap/c/d0/a 的类型调用。** 最低冲突不是“缺隔离 room”，而是其修改了帽盘的边界向内导数，从而不保留当前同一 c 的 whole-annulus map；其字面 transported old prescribed **第一向量**仍非零，不等于保留旧整个二维正常盘标记或旧 MarkedBoundaryFrame。

当前最小非重复入口已收紧为：在**已存在**的实际 c/隔离 product 中，构造单位圆边界上的真实四实 native polar coordinate adapter，逐点证明原 prescribed 第一列等于该 chart 的 e1 导数。精确公式、类型、IFT API、时钟平移与方向符号见 `POLAR_ENTRY_RAW.md`。该叶不改 cap，不重做全 cap/g 隔离，不声称修复或整数零；它为以后 literal multiPatch 迁移提供真实输入。

当前原始输入还没有在所读直接链中供应 relative spin/parity、e 的偶性，或 prescribed relative pairing 的零结论。不能从 orientability、disk contractible、core nullity、finite signed count 或同一 free frame 推出这些。若坚持原 whole-annulus/c 标记全部不变，现有任意整数边界 twist 无法满足该规格；内部 cusp/kink 路线还需要真正的相应模型/粘贴/整数变化与具体 parity 供应者，本次没有找到可直接调用的 producer。这个结论不否定具体 ieMarkedChart 的零性质，也不把形式化缺口说成数学开放。

## 原始当前已经给出的条件：不要再造 room

实际原始构造 `IncomingImmersedCapCore.lean:27` 使用 actual incoming cut nullity 调用 NativeImmersedCap；随后 OriginalCapReady / 当前完整 Ready 保留同一 d0/cap/a、同一 c=ieMarkedChart、同一 g 和完整原始见证。其重要刚性字段是

`∀ z, |‖z‖−1|<a/2 → d0 z=c(z,β) ∧ cap z=c(z,β)`，

以及 `RelativeReplacement d0 cap (ball 0 (1−a/2))`。这不是仅边界点相等。

当前保护链已经真证：

- `MarkedBoundarySolidTorus`：同一 c 的 whole annulus × normal ball，真实开/闭嵌入和 zero axis=cap；
- `MarkedBoundaryRefinement.whole_product_clear`、`.whole_cap_recognition`、`.closed_clear`：整个 distant cap image、整个 g source image 避开；实际 product 中遇整个 cap iff normal=0 且源参数相等；
- `PlacedMarkedBoundary.product_in_open/closed_in_open`：同一真实参数 product 收在调用者 U；
- `ProtectedMarkedCarrier.physical_no_g/physical_in_U/cap_in_physical`：整个 carrier 对 g 避交并识别整个 cap；
- `ProtectedAmbientCollar`：正、逆全时固定整个 cap 与整个 g。

这足够供应新的坐标 adapter 的小盒及其避交/U。**不是**尚缺一个孤立 boundary room。`actual_marked_boundary_refinement/BoundaryRefinementMain` 和 `OriginalBoundaryIsolationConsumer` 的实际成功回执已核对，未因早期 leaf 报告而误报 full refinement 未证。

## 旧修复最底层实际做了什么

### 原生 room 比当前接口强在哪里

codex-2 `actual_native_twist_room/source/NativeTwistRoomTarget.lean` 的 NativeRoom 不只是“一个 ℝ⁴ chart”：

- 用原始 `TubeArcData/OpenTwoMatchedEdges/OpenWholeCollar/ProtectedGenericDisk` 绑定 lens；
- baseline 精确为 `chart[t,0,σ,0]=B.beta(lowerRibbonSource(σ,t))`；
- sheet 精确由 q2=q3=0 定义，且是实际 normalSphereProduct 的 normalSlice；
- `.canonical_lift` 把 chart e1 导数绑定到独立原球面弧的 canonical source normal；
- `.source_side/.source_interior` 保证 σ≥0/σ>0 分别为 lens/内部；
- 旧 prescribed trace 必须是 `LiteralTheta`，不能用任意有利 section 替换。

当前 c 的单位圆 collar、clear product 和 native quotient bundle 已供应；**没有供应这些 lens/sphere/独立弧 trace 的同一性**。对本轮最小单位圆迁移，不需要强行新造整套 global normalSphereProduct/Whitney lens；应抽出实际 chart/局部 source/第一规定列的直接 diagram，复用模型定理。

### 模型的真 Four 排列和边界变化

`ClosedPatchTarget.lean:14` 的 `straightBaseline(u,v)=![u,0,v,0]`，`:41` 的 `e1=![0,1,0,0]`。Four 顺序是

`(q0,q1,q2,q3)=(longitudinal time u, prescribed-normal x, inward-source v, other-normal y)`。

`IntegerFrequencyPatchTarget.lean:15` 的真实 multiPatch 与上述顺序一致；沿底边：

- `multiPatch m(u,0)=![u,0,0,0]`，边界点值不变；
- longitudinal derivative 是 `[a,0,0,0]`；
- inward derivative 是 `[0,sin(angle_m m u),cos(angle_m m u),−sin(angle_m m u)/2]`。

因此一般 m 改变 cap 的 boundary inward derivative，不能保留原 whole collar map。真正 model e1 不在该新 tangent range 已在 codex `actual_integer_frequency_quotient/source/FrequencyBottomReading.lean:56` 的 `bottom_e1_not_range` 证明；其非零 native quotient 迁移也已在 `IntegerPrescribedBottom.native_bottom_class_nonzero` 证明，不该另派重做线性代数。

实际 native prescribed nonzero 中，真正困难的旧识别是 `multi_actual_bottom_lift`：OLD 独立 prescribed lift 正是实际 chart e1 的非零倍数。当前单位圆所需新叶是**同一 physical Γ 的 chart-derived 第一列到实际 polar chart e1 的等式**；不能直接套旧 sphere canonical_lift，也不能只说两者都是某个正常向量。

### 已有实际全局 producer

- codex-4 `actual_global_boundary_twist_insertion/InsertionFinal.globalBoundaryTwistInsertionTarget_holds`：Bool 两种真实改盘；
- codex-2 `actual_integer_global_boundary_twist_insertion/IntegerGlobalFinal.integerGlobalInsertionTarget_holds`：真实任意 m、负向 cutoff/paste、开 plateau、rank/interiority、真实 source inverse、实际 derivative 与 finite added-sheet incidence；
- `UniformInsertionCore.originalUniformInsertionTarget_holds`：同一 room/τ/ε 在 ∀m 之外，m 只改变 η/domains；
- `IntegerPrescribedMain`：同一旧 prescribed vector 在实际新 disk 的 quotient 中仍非零/连续，不选新 favorable sigma；
- `ZeroPrescribedMain.originalZeroPrescribedFramingTarget_holds`：匹配新旧真实正常坐标，实际整数变化 old+sign*m，内部选 m 抵消并给真实非零 section 延拓；
- `ZeroLedgerCore.originalZeroLedgerTarget_holds`：真实 lens 交点账本、whole collar 与两 corner germs 后继，不能误报未证。

旧 `generalRelativeMatchingTarget_holds` 的 raw 仍是 lens B/B' telescope；虽然其数学核心只依赖源包含和真实 equality germs，当前 unitdisk 仍要作实际源参数适配，不能把一个声明换命名空间就宣布可用。

## 哪些字段不能被复制到新 cap

旧 `multiInsertionLaws` 保留 physical frontier 上的 **point equality**，支撑外 genuine germs、两角点 germs，以及真实 modified whole collar。它不保留旧整个 collar map。

当前若用整数边界 strip 得 capNew：

1. `capNew` 必须明确作为新对象。原 cap 保留作参照；不能把 capNew 填回 old cap 字段同时声称 SAME cap。
2. 可以维持原 attaching unit circle 的每点物理值，以及同一 c 第一 prescribed ray/vector；但需要新 `ActualBoundarySection capNew disk refl`，字面 quotient 是 `markedColumn capNew c β hbNew … 0`。这里 markedColumn 只需 boundary value equality，可用于新 cap；**MarkedBoundaryFrame** 还需要 c.horizontal=DcapNew 和两个 old normal columns 的 basis，这些一般已不成立。
3. 原 `capNew(z)=c(z,β)` whole annulus、原 `RelativeReplacement d0 capNew innerBall` 一般失效；若保留 d0，只能另证适当 boundary-fixed replacement，不可冒充原固定整 collar 的 relation。
4. 新 cap 的正常 bundle/坐标、same-G plumbing/free family、R/Dov、whole-cut/collar、Γ比较与整数数据须重新建在新 cap 上；原 g 与 F 的见证可保留。原 self/mixed finite packet 若支撑在已保护 product 内，旧远处交点的 germs 可以复用，但需要实际 proof 说明新 strip 没产生相应新 self/mixed 点，不能直接复制依赖 cap 的类型。
5. 旧 lens ZeroLedger 的新 WholeCollar map 是改盘 map；只在两个 corners 记录旧 map 的芽。这不等于当前 unit circle 上 old c 的 whole-annulus 固定。

还要区别第一 Γ ray 和整个 old normal two-disk marking。模型在 sin(angle)=1、cos=0 时，对小 v>0 有新 cap 点的 q2=0，且 q1=v、q3=−v/2+v²。它们进入旧整个正常二维 plane；所以 old whole-normal-disk `whole_cap_recognition` 可在任意靠边的小尺度失效。第一 ray q3=0 则有实际额外 hit 在 v=1/2（模型 addedSource），需新半径/避交控制；不能把“prescribed section 非零”说成原整个 solid-torus map 对新盘仍是 tubular collar。

## parity / 内部 cusp 路线的实际状态

旧 arbitrary m 边界 twist不需要先验偶性：它改变 boundary inward derivative，因此能调整整数一步一单位，同时保留 literal prescribed first section。其成功不供应“固定原 whole annulus 的任意整数调整”。

若要保持原 entire collar/c/Γ两个法向列，内部 cusp/kink 是另一条路线。当前直接相关源没有已形式化的 actual current-cap interior-cusp producer、其 ±2 正常整数变化、相应 actual g/self/mixed bookkeeping，或 original prescribed e 的 relative spin/parity supplier。模型“有限 Σ 的 correction 是−2Σ”不是当前 prescribed e 偶性的证明。ambient orientation 不是 spin；同一 cap 的 normal bundle可平凡化也不使指定边界 section 的整数为零或偶数。

因此没有证据把内部 cusp 路线作为“全部输入已经到齐”的可立即整数清零任务。具体原始 chart 的 tangent/peripheral framing 可能帮助证明 parity/total zero，但要新证真正桥；本轮不重做 root 当前 protected-complement 物理同伦，不把其尚未完成结论预记为零。

## 最小可执行后继与真实 consumer

首叶是 `POLAR_ENTRY_RAW.md` 的实际 unit-circle polar adapter；旧 finite model、隔离、正常 bundle、degree/count 已有，不重做。后继最多三个精确节点：

1. **当前 c 的 polar adapter与第一 native 列识别**：不改 cap，以同一现有 protected product 为范围。真实输出是 local PartialDiffeomorph、baseline cap、v inward、e1=literal Γ column，包含从 IFT0 到旧 model center1/2 的实际平移与方向。
2. **实际 unit source paste + 新 cap 的 literal prescribed section**：把已证 multiPatch/negative cutoff 放进上述真实 chart，给 capNew、support/boundary point equality及 source/paste derivative；用现有 bottom_e1_not_range/native quotient 和 whole unchanged germs 返回字面新 sigma，不能返回旧 M。之后移植 existing matched-coordinates/bottom integer/excision来算 actual new-minus-old integer，保持真实 orientationSign。
3. **改盘账本与新 collar/Γ接口**：保留 g/F/旧历史，重建 capNew 相关类型；若仍要求 old c whole-annulus 与 old二维mark全部不变，则这条任意整数 boundary-twist分支规格冲突，不能派单成“照抄旧 Ready”。应转回原始 total/parity 证明或真正内部 cusp 契约。

真实 consumer 是当前 original cap/g 的 prescribed obstruction 后继，而不是 old lens 重命名。首叶没有 zero 结论；第二叶没有未经证明的独立 Whitney identity；第三叶不把不同 cap 的 existential 混合。

## 证据

`EVIDENCE.json` 固定 35 个直接相关 source（另追加精确 full-refinement providers）及其锚点、原始 zero修复/整数model/insertion/quotient 的固定 Git cues、13 份精确成功回执。当前 source/snapshot/log/object 绑定核对均实际匹配；没有新编译。旧 `FrequencyBottomReading-003` 成功日志有 2 条 warning，保留记录，未称零警告；其他所选回执零 warning。仅源诊断，不是对旧库一次新的独立 std3/语义验收。首叶源码契约未编译冻结，需 root 实际 elaboration 后才可记已启动/已证。
