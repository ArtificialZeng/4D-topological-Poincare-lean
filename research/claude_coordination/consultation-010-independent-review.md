# consultation-010：B/C 的独立方向复核

结论：**采纳“优先真实几何生产者、严格保留 pair/mark 区别”的原则；否决“8.1 是唯一余项、可直接包装 α 喂 9.1”及“H₁ 秩 2 判定 framing 错误”的具体建议。** 当前最短真实下一目标仍是同一个实际单-kink filling 上的完整 retained-solid-torus **setwise pair** 识别，而不是再写一个抽象 sphere 包装。

本次仅审读原文指定段落、现有 sphere-shrinking 接口、Casson round2 两源/进度和 `CandidateTargets.lean`；不新增 Lean，不修改咨询或证明源码，不派 agent。未重新扫整个参考库。

## B：8.1、9.1 与实际几何依赖

1. **采纳：8.1 确为深且未闭的几何收缩目标。** 原文印刷 p.431、本地 `research/sources/freedman1982.txt:3073–3091`，通过三个实际 decomposition projections、star-like neighborhoods、相对逼近拼合，得 `α : H → CH/{gaps⁺}` 为 ABH。这是直接证明 α 的 ABH；不是先验证 α 的 singular set 条件再调用 §9。§8 开头 `:2855–2897` 明确 α 的三类分解元素依赖 §6 的 Whitehead continua、diagonal blocks 和 threaded flat disks。现有裸 `LevelTree` 并不自动提供这些几何数据。

2. **否决 B1 的“唯一余项”和据此降级 5.1。** 论文在 §6 组装时只余 8.1/9.1，是作者已经建立 §§2–6 几何之后的证明顺序，不是当前仓库的完成清单。印刷 pp.412–413，本地 `:2297–2349` 显式消费：§5 的 design embedding 与实际 attaching collar；2.1 的 `CH \ attaching ≅ ℝ⁴`；8.3 的 quotient pair 识别；实际 quotient map β；gaps 的定量 null 控制；singular set 的 nowhere density；最后 Corollary 7.1 的相对固定。不能因论文在此前“已经用过”5.1，就当本工程已完成受控 reembedding/design 或其模型认证。

3. **否决 B2 要求的“α → sphere 自映射直接包装”。** §6 真正用于 9.1 的是另一张 map：先用 8.3 把 `Q = CH/{gaps⁺}` 识别到标准 handle，再从 **β : CH → Q** 删除 attaching regions、以两侧已知 `ℝ⁴` 结构作单点紧化，得到 `f : S⁴ → S⁴`（`:2301–2309`）。随后才核查 f 的假设并用 9.1；相对 attaching collar 还要用 7.1（`:2339–2349`）。α 的方向、定义域和 fibers 都不是 β 的这一输入。把这个步骤叫“包装”不能消去上述两侧 Euclidean 识别或几何 gaps 控制。

4. **当前可复用定理应按真实签名引用。** [AlternatingShrinking.lean:129](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/AlternatingShrinking.lean:129) 的全名是 `Poincare4D.nearHomeomorphism_of_flat_singularValues`（不在其内部 `AlternatingShrinking` namespace）。输入是 `f : DiagramSphere → DiagramSphere`、continuous、surjective、`HasFlatCellNeighborhoods (SingularValues f)` 和 separate `IsNowhereDense`，输出 `NearHomeomorphism f`。`DiagramSphere` 固定为 S⁴，见 [AdmissibleDiagram.lean:21](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/AdmissibleDiagram.lean:21)。这是已证的明确 flat-neighborhood 版本，不宜不加限定地当作原文任意维数、任意 tame-zero-dimensional 表述都已接通。

   `HasFlatCellNeighborhoods` 真实要求任意小邻域中有**整个 ℝ⁴ 的 open embedding**，其闭单位胞腔包含于该邻域，且其边界避开 singular values；源码还明确未证明它与一般文献 tameness 定义等价，见 [FlatCellBasis.lean:7–28](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FlatCellBasis.lean:7)。这不是咨询中未定义的“三成分 `IsFlatSingularSet`”。`NearHomeomorphism` 是实际一致逼近定义，见 [FiniteShrinking.lean:16](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FiniteShrinking.lean:16)。

5. **B2 的 Lean 草图不可直接采纳。** 当前 API 不是 `IsFlatSingularSet`；一张一般 `ContinuousMap α` 也没有可直接使用的 `α.symmOn`，更不能对非单射分解 map 偷设连续逆。仅两个 `MapsTo` 谓词也不是相对 ABH 或 pair homeomorphism。提议还没有实际 `GapQuotient`、properness、非紧 ABH 的 majorant 控制或真实几何 CH 认证。不能用一个新 opaque quotient/假设结构把这些义务吞掉。

6. **零-kink sanity check 仅可作单独基例，不能混入无限 CH 量词。** [CandidateTargets.lean:35–39](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean:35) 的 `NoTerminalVertices T` 要求每个现存 vertex 的 `kinkCount > 0`；根零-kink 的对象不满足它。标准 handle 上 identity/empty-singular-set 是有用的独立接口基例，但不是 genuine no-terminal 树的 witness。裸 LevelTree 可以有 terminal vertices，且现有候选空间并非按定义就是标准 handle；不能由“不是一行 rfl”反推其定义错误。

## C：有限 cut 数据、最终 retained torus 与 framing

**采纳 C1 的一般警告，但否决它已诊断当前源码犯错。** 有限未标记边界计算不推出无限 CH pair；setwise pair 也不自动给指定 marking 逐点相容。但当前源码已经把这些对象分开了：

- [CandidateTargets.lean:53–89](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean:53) 删除 physical boundary，只保 open root attaching region；`CandidatePairStandard` 与更强 `CandidateMarkedStandard` 是两个不同、未证的命题。它并未把所有有限阶边界当作 attaching region。
- [Round2ActualRoofTori.lean:188–216](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/casson_relative/Round2ActualRoofTori.lean:188) 的左侧明确是 **原整 band ∪ 整 paired co-core foot**；terminal 也是实际 filled torus 的 cut-preimage **再并入两整 feet**，然后才等于两个坐标 solid tori。这不是“最终 retained torus 等于 Hopf 双环面”，也不是全部有限边界三流形的识别。
- `PROGRESS-round2.json` 明说 full setwise pair / corrected pointwise mark 未证；`HANDOFF-round2.md:65–91` 把实际 full framed band surgery 和未建立的旧 chosen-tube 比较列为缺口。本次已独审的正结果没有越过这一范围。

**否决 C2 的 H₁ 判 framing 及“可判生死”。** 由两个 solid-torus 分量形成的并集有两份 H₁，并不能判断任一分量的 framing。对一个固定 solid torus 改变法向旋转整数，也不改变其抽象 H₁。这里比较的甚至是 surgery 前**添加 feet 的两分量完成体**与 surgery 后应保留的一个 attaching solid torus；秩差首先反映不同集合/阶段，不能推出具体 framing 错误、无法做后续手术或“非平凡 framing 的 kinky-handle boundary”。H₁ 至多可排除两个已明确声称同胚的特定空间，不能替代带完整 normal 参数的手术追踪。

**保留独立 ambient B⁴/S³ 中相对标记检验，但不直接等同弱 Whitney θ。** 原文 `:1083–1102` 的 θ 是 Whitney disk 边界法丛截面，明确允许它不能延拓，并通过奇异 extension 作 weak move。它与 generator/parent attaching solid torus 的 Kirby framing 之间还需实际比较；不能直接要求两者就是同一个“0”。此外 Thm1.1 的 setwise pair 结论与固定参数乘积标记仍须区分。

## 最短真实下一目标

继续当前 actual explicit-tube 单-kink 空间，而不切换到旧 chosen-tube 候选：令 `A_sign` 为 `FiniteSingleCancellation.Filled sign` 中 **实际** `parentInclusion ∘ correctedMark` 的完整 range。构造同一个填充空间到标准 compact handle 的 homeomorphism，把 `A_sign` 整体送到标准 outer solid torus 的完整 range。所有 normal closed-disk 参数与原 generator tube 的 framed band surgery 必须共同追踪；不得把 two-roof completion 的 feet 留在最终 attaching region，也不得额外假设欲求 homeomorphism 保持当前 cut/co-core 坐标。

这正是 [HANDOFF-round2.md:10–31、78–91](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/casson_relative/HANDOFF-round2.md:10) 的未证 **setwise pair** 目标，可实际消费已有 filling→B⁴ 和当前整 band/foot 位置。先证 setwise；指定 corrected 参数是否可延拓随后再定，不能先强加。它仍不等于 [CandidateFiniteCancellation:104](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean:104) 的旧 chosen-tube 全参数目标，除非另有真实比较。

即使这一有限原型关闭，之后仍须认证实际 infinite model 的零-framed/受控几何，完成需要的 5/6 design，再生产 §8 的 α 与 §6 的 β/sphere map/relative collar 数据；不能用本报告或论文顺序给它们记完成量。

以上是只读数学/接口审查，无新 Lean 声明、编译或公理证明。引用原文以本地 OCR 指定行段为据；OCR 中部分公式图像缺失，未据缺失处补造完整公式。
