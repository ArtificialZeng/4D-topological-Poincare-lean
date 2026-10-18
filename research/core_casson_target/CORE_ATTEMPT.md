# 核心转向：实际尝试与未解义务

本次目标是已知定理的 Lean 形式化。四维拓扑庞加莱定理在数学上已有证明；本工程尚未完成其形式化。本文不把目标的陈述、编译通过或定义的公理检查算成目标的证明。

## 本次停止了什么

停止继续扩展 standard-slice / triangular-coordinates 等局部坐标分支，保留其已有文件和真实验证状态。主线仍冻结在 527 模块。之后新增引理必须指出它向下列一个**具体未证目标**提供哪个输入，并展示该输入在实际对象上的实例；仅增加 import 不算接通关键路径。

## 现在把核心目标写在实际空间上

`CandidateTargets.lean` 已直接使用 canonical 的 `LevelTree`、实际附着商及其极限，而不是新建一个把目标作为字段的抽象结构。

1. `NoTerminalVertices` 排除现有 `LevelTree` 允许的叶子。原文 pp.393–394 要求所有路径可无限延伸。
2. `retainedSet` 保留实际极限的内部以及**根附着区域的开法向盘**。它删除其余物理边界及根附着区的法向圆周。原文 Theorem 1.1 的标准对是 `(D² × int D², ∂D² × int D²)`，已经目视核对 p.361 的 PDF；不能把第二个盘误写成闭盘。
3. `CandidatePairStandard` 要求整个空间的同胚把整个附着区域送到标准附着区域。`CandidateMarkedStandard` 另外要求参数逐点一致，明确标成更强目标；不能从原文的 setwise pair 结论直接宣称后者。
4. `CandidateFiniteCancellation` 是一个真实几何检验：给当前父块的全部标准生成管附上零 kink 子块后，必须构造实际四维球同胚，并在整个外侧实心环面上与候选 correctedMark 逐点相符。

这些是**未证明的 Prop 定义**。`candidate_cassonHandle_standard` 也没有证明。文件没有通过新增公理、占位符或字段把这些目标变成可调用的定理。

仍不能把候选空间正式命名为“任意 Casson handle”：当前 raw 附着映射与原文零标架的几何对应尚未证明。无限延伸、拓扑流形性质、标记的单射性与连续性都不足以替代这一对应。这里为旧模型增加了可检验的目标，没有凭重命名证明模型正确。

## 尝试 A：从现有实际商证明标记有限消去

尝试把父块的商表示与实际零 kink 子块一起消去，得到标准紧把手。已有 `FiniteKinkActualChildren` 确实提供子块附着后的空间和包含映射；`FiniteCorrectedOuterMark` 确实提供完整环面的参数修正。故 `CandidateFiniteCancellation` 的每个对象都能直接在现有库中指认。

但其两个关键输出尚无构造：

- `h : FilledParent sign ≃ₜ StandardCompactHandle n` 的双向连续映射；
- 对每个环面参数 `a` 的等式 `h (parentInclusion (correctedMark sign a)) = standardMark a`。

`SliceFoldComparison.quotientHomeomorph` 不能直接填入：它需要先给出实际切开四球同胚及完整足部公式，完整管公式还另有输入；它的终点是 dotted complement，未完成上述全部 cap 附着，更未识别完整外侧标记。将这些输入当结构字段传入，会保留原来的几何缺口。

还有一个对象对应不能省略：`BranchingData.frontierPort` 和 `FiniteKinkActualChildren.attachMap` 实际使用 `FiniteKinkGeneratorTubes.tube`，其底层是 `BoundaryProtectedTube`。最近的显式整管比较使用另一套 `ExplicitFiniteGeneratorTubes` / `ExplicitPeriodicTube`。后者文件末尾证明了中心圈与前者相等，却没有在该接口中给出整条带标架实心环面的相对同胚或同痕。因此不能将显式管的几何结论直接代入当前无限塔；必须证明完整管比较或明确重建附着并验证其几何资格。这正是需要消费者检验的地方。

`FiniteCorrectedOuterMark.correction` 的数值是已经证明的正常绕数修正，但该文件自身明确不将其等同于 Kirby 零标架。Freedman p.394 footnote 8 的零标架判据是在填入标准把手后得到带无结附着环面的四球；当前的代数等式不是该球对同胚。

这里还核到了明确的附着公式差别。令 `τ` 为 child 的 `markingTwist`，现有粘合关系是 `outerMark(a) ~ attachMap(a)`，故在 correctedMark 参数下是 `correctedMark(a) ~ attachMap(τ(a))`。`CandidateTargets.raw_attachment_on_corrected_mark` 将这个**完整环面上的等式**写成 Lean 证明。若后续校准证明 correctedMark 才是所需零标架，期望的粘合应为 `correctedMark(a) ~ attachMap(a)`；保留 raw childMark 写法时，父侧就要使用 `attachMap ∘ τ⁻¹`。这不是凭空宣布原模型错误：零标架校准尚缺，必须先证明；但中心圈等式确实无法检查这一全参数义务。

**尝试结果：没有构造出这个同胚或标记等式。未关闭有限几何消去节点。** 下一次在这个方向的工作必须给出该目标的证明项或指出并修正该目标在数学上的具体错误，而不是再输出一批没有实际消费者的坐标引理。

## 尝试 B：直接复用参考库 Morse 消去

逐字读取了参考库 `Morse/Cancellation/FirstCancellation.lean`、`CancellingPair.lean`、`CancelPair.lean`。`exists_cancel_pair` 是实质定理，并非缺失或公理；但其输入要求实际光滑流形、Morse strip、两临界点、相邻指数，以及 `GradientLikeStrip` 的唯一穿越轨道和相应导数满射。其输出是消去临界点后的函数，并不直接输出上面的带标记球同胚。

当前 `FilledParent` 的拓扑商和 C⁰ 图册尚未产生这组数据。用 `Handle.Manifold.chartedSpaceOfHomeomorph` 输送光滑结构也不解此问题，因为它先要求已有同胚。`Handle/SmoothStage.lean` 的 `IsSmoothHandleStage` 另固定为三维，不能未经证明直接实例化成四维。

**尝试结果：参考库有可用基础设施，但本次没有从实际父块构造它的消去输入，也没有推出完整外侧标记结论。不能把“发现同名定理”报告为复用完成。**

## 尝试 C：Theorem 5.1 的真正第一步

从原文 pp.392–397 追溯：Theorem 4.5 的 Mitosis 是六阶到十三阶的相对重新嵌入，5.1 使用其中的十二阶段，再把较高六阶部分放入直径趋零的互不相交四球。这里需要保留低阶脊、附着区域和相关补空间的基本群控制；平凡的抽象 π₁ 映射不是所需嵌入。

当前的 `attached_centerCircle_nullhomotopic` / `attached_canonicalCircle_nullhomotopic` 只给出在已经附着的新空间中零伦。它们不在原来的六阶空间内制造新塔，不给出所需补空间中的几何对偶球，也不给出固定边界的环境微分同胚。因而不能作为 Mitosis 的证明项。

精确原文及模型审计由同目录 `FREEDMAN_5_1.md`、`MODEL_AUDIT.md` 补充。原流形到 proper 五维乘积的后续义务见 `ORIGINAL_SPACE_BRIDGE.md`。

**尝试结果：没有关闭 Theorem 5.1、Mitosis 或 Casson 相对标准化。** 写出其前置目标及辨认失败点是本次方向纠正，不是深定理已经取得证明进展。

## 验收与信心

接下来的实质验收以未证几何命题是否获得无占位符证明项、是否在实际对象上满足其全部输入为准。模块数、声明数、编译数及定义的公理检查不用于估算完整形式化的百分比。

目前没有证据支持承诺独立完成整个项目，更没有依据给出可靠的数值成功率。本次可确认的结果是明确了真实对象和失败义务，并冻结了离开局部循环后的任务边界；完整形式化仍未完成、未提交。
