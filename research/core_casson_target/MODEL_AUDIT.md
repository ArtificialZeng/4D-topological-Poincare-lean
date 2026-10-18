# 核心 Casson 模型审计

基线：canonical **527 / 8834**。本报告只读核对实际定义和 Freedman 原文，不新增证明、不改变原模型。`CandidateTargets.lean` 的 16 个对象/命题定义不是这些命题的证明；其中唯一新增诊断定理也不证明 Kirby 零标架。

## 结论

现有工程能表达任意有限层宽、任意各节点 kink 数和符号的**实际无限分支 plumbing 商空间**，不再仅是线性塔。但它尚不能无条件称为 Freedman 意义下任意 Casson handle：必须核实完整标架的生成元附着和子块外标记。此次发现两个直接影响现有终点的对象差别：

1. `BranchingData` / `FiniteKinkActualChildren` 使用旧 `FiniteKinkGeneratorTubes.tube`，不是最新具有完整 literal 参数合同的 `ExplicitFiniteGeneratorTubes.tube`。两套管仅有中心圆相等合同，不能据此传递标架。
2. 子块实际粘合使用 `outerMark`，不是已构造的 `correctedMark = outerMark ∘ markingTwist`。在修正子标记中读取同一个旧商，父侧出现的是 **正向** `markingTwist`，而不是恒等。

因此首要任务是一个完整带标记的有限把手识别/消去命题及其真正模型消费；继续证明中心圆零伦或新增局部图不能替代它。

## 1. 实际树和空间：已有哪部分

`Poincare4D.FiniteBranchingPlumbingTower.LevelTree`，`BranchingData.lean:12–17`，只存储：

```lean
width : ℕ → ℕ
width_zero : width 0 = 1
kinkCount : (d : ℕ) → Fin (width d) → ℕ
sign : (d : ℕ) → (v : Fin (width d)) → Fin (kinkCount d v) → Bool
children : (d : ℕ) →
  Fin (width (d+1)) ≃ Σ v : Fin (width d), Fin (kinkCount d v)
```

每个父 kink 恰有一个后继子块，每个后继节点恰有一个父节点；按深度编号排除了有向环，根层只有一点。各层有限，但宽度和 kink 数无统一上界。任意有限分支带根符号树可在逐层选择编号后按此形式编码；现文件没有单独的“所有抽象树到此编码”的形式化定理，不能把编码能力误报成已证明的分类定理。

该类型允许叶子和整层消失。`BranchingTower.lean:110–126` 明确处理空层，`InfiniteBranchingBoundary.lean:113–128` 明确保留叶块的边界。真正无限 Casson 树应另要求纯组合条件

```lean
∀ d (v : Fin (T.width d)), 0 < T.kinkCount d v
```

这对应 Freedman 印刷页 393–394：所有从根向外的有限边路径可无限延伸。它是合理的树输入，不是标准性、嵌入或标架字段。

`BranchingTower.lean:15–29` 用实际 ordinary adjunction 递归构造整个紧 stage；`InfiniteBranchingTower.lean:27–81` 用去掉当前完整附着迹的开 stage 构成真实 sequential quotient。`wholeInclusion` (`93–118`)、紧集包含在某完整 stage (`132–141`) 和 `InfiniteBranchingFinalTopology.lean:16–47` 的完整 stage final-topology 判据都已证明。开 stage 技术没有暗换原塔拓扑。

有限 block 本身是 `FiniteKinkQuotient.lean:14–42` 中 n 个实际 signed local pieces 与一个有 2n 孔的 outside disk bundle 的商；这不是假设它是标准把手的结构。现有半空间 atlas、紧致性、分离性、生成元杀灭和无限极限简单连通等结果也不是带标记 Kirby 分类。

## 2. 应保留的边界：原文的对与当前类型

Freedman 印刷页 380–381（本地原文约 `998–1025` 行）定义

```text
T_n^- = interior(T_n) ∪ attaching-region(T_n),
CH = direct limit of T_n^-.
```

标准开 2-handle 是 `D² × open D²`，附着区是 `S¹ × open D²`；法向盘应为**开盘**。不能用整个带其余边界的 raw limit，也不能删去所有边界而丢失附着区。

可直接使用的真实符号为：

* `InfiniteBranchingPlumbingTower.Boundary.physicalBoundaryLimit T`：`InfiniteBranchingBoundary.lean:42–43`；其闭性、全图 normal-zero 相容性及 manifold-boundary 等式在同文件 `140–198`。
* `Boundary.rootMark T`：同文件 `95–101`，完整闭法向盘上的实际闭嵌入；其整像属于 physical boundary (`103–111`)。
* `FiniteKinkPorts.outerRadius n = 4*(n+1)`，`FiniteKinkPorts.OuterTorus n = sphere(0,outerRadius n) × closed normalDisk`。

令 `v₀ := FiniteBranchingPlumbingTower.rootVertex T`、`m := T.kinkCount 0 v₀`。根代理当前候选的精确公式是正确的模型起点：

```text
OpenAttachingRegion T = sphere(0,outerRadius m) × ball(0,normalRadius)
rootOpenMark T = rootMark T ∘ (a ↦ ⟨v₀,a.base,closedDiskInclusion a.normal⟩)
retainedSet T = (physicalBoundaryLimit T)ᶜ ∪ range(rootOpenMark T)
```

这删除其它所有物理边界，包括 root normal-circle edge，而保留根的开放法向盘附着区。`Interior.Space` (`InfiniteBranchingInterior.lean:35`) 删掉全部 physical boundary，仅适合作为内部空间，不能替代这个对。尚需实际消费证明 `retainedSet` 是相应的开子流形、其唯一保留边界是上述根附着区；目前定义该集合本身并不证明它已是几何 Casson handle。

原始根标记和修正根标记的**集合像**相同：`FiniteCorrectedOuterMark.range_correctedMark` (`81–89`) 且 twist 保法向模长 (`44–54`)。因此 setwise pair target 可以保留现根像。要求整个参数逐点等于标准附着标记则更强，需要独立的标架归一化；不能由 Theorem 1.1 的 setwise pair 陈述直接得出。

## 3. 第一处尚未成立的完整粘合等式

真实 `FiniteKinkMarkedAttachment.childMark` 位于 `FiniteKinkMarkedAttachment.lean:18–19`：

```text
childMark childSign (k,a) = (k, outerMark (childSign k) a).
```

`FiniteCorrectedOuterMark.lean:21–22,32–42,61–62` 给出实际构造

```text
ε(sign k) = if sign k then −1 else +1
correction sign = −2 * Σ k ε(sign k)
τ_sign = markingTwist sign
correctedMark sign a = outerMark sign (τ_sign a)
```

其法向参数是 `phase(circleCoordinate a.base)^correction * a.normal`，中心圆逐点固定。现有计数证明证实它属于所构造 normal-field 类的零计数边界类；文件顶部也明确没有把它认定为父 Kirby 零标架。

对**当前** ordinary quotient，完整正确等式是根代理新诊断定理 `CandidateTargets.lean:115–125`：

```text
childInclusion (correctedMark childSign_k a)
  = parentInclusion (attachMap_k (τ_childSign_k a)).
```

而零标架候选想要的接口是右侧 `parentInclusion(attachMap_k a)`。两侧映射均有已证单射性，所以不能在整个实心环面上任意删掉这个 twist。中心 `a.normal=0` 时两式吻合，正好解释为什么已证 π₁ 杀灭不能发现该差别。

若之后证明 `correctedMark` 确是所需子块标记，而父管已独立识别为零标架，则有一个具体而非“补字段”的修复：以 `correctedMark(q) ~ attachMap(q)` 构造新的实际 adjunction。等价地，若保留 raw child map，父 map 必须是

```text
attachMap ∘ τ_child.symm
```

这里是**逆** twist。现旧商以修正子标记读取时出现的是正 twist。还未证明哪一候选等于 Kirby 零类，故本报告不把该参数诊断偷换为已证明 raw 塔不标准；它精确指出现有证明没有关闭的合同。

## 4. 实际塔用的是哪条管：不能错接最新成果

`BranchingData.lean:54–62,85–87` 和 `FiniteKinkChildrenAttachment.lean:18–21` 引用的是 **`FiniteKinkGeneratorTubes.tube`**。其源文件名为 `FiniteGeneratorTubes.lean`，`2,26–29,71–75,102–105`：它运输旧 `BoundaryProtectedTube.tube`，底层是旧 choose 合同，未保留完整 periodic-family 规范。

最新具有完整 Re/Im 参数合同、同一 S³ 整管比较和保护性的来源是另外的 **`ExplicitFiniteGeneratorTubes.tube`**（`ExplicitFiniteGeneratorTubes.lean:2,17–20,62–65,93–96`），依赖 `ExplicitProtectedTube`。同文件约 `163–172` 的 `coreCircle_eq` 只比较中心圆，不是两个 `S¹×D²` 映射的整参数等式，也不是相对同胚或 isotopy。

因此最新单 kink 的 cut/dumbbell/standard-fold 全管识别不能直接当作现 `BranchingData` 的 preferred-framing 证明。必须在核心层明确选择：

* 证明旧管到显式管的完整 framed relative comparison；或
* 明确用显式管和已经校准的子块标记重建实际塔，再证明所需所有几何结论。

任一方式都必须真正证明整个 `S¹×D²` 的附着合同；仅沿中心圆的同伦不足。对旧弱 choose 合同，整数 fiber twist 保持已保留的中心/嵌入性质，所以这些性质本身不能排除 framing 的整数差别。

## 5. FilledParent 有限消去目标的数学评估

Freedman 印刷页 **394 脚注 8**（本地原文 `1608–1614`）恰提供独立的有限测试：把各子 kinky handle 经标准嵌入填成普通标准 2-handle 后，零标架应使 `(k ∪ H_i, ∂^-k)` 成为 `B⁴` 与其中非打结实心环面的对。这不是随意选出的新等价定义。

故当前实际候选

```text
FilledParent sign = FiniteKinkActualChildren.Next sign (fun _ => 0) (fun _ => Fin.elim0)
∃ h : FilledParent sign ≃ₜ
    (closedBall 0 (outerRadius n) × closedBall 0 normalRadius),
  ∀ a, h(parentInclusion(correctedMark sign a)) = (a.base,a.normal)
```

是合理、可证伪、与脚注直接相接的**强几何任务**，不能视为已知定理。此处零-kink 子块的 correction 为 0（`FiniteCorrectedOuterMark.lean:29–30,119–122`），没有上一节的非零子 twist 问题。`−2 Σε` 与已固定的 raw `+2 Σε` 交数约定相容，未发现仅凭符号就应改成相反数的理由。

但有两项保留：

1. 脚注首先给的是非打结实心环面的 **pair** 识别；要求 `a.base,a.normal` 完整逐点保持，还需证明该 pair 识别中的参数归一化可延拓，不能略去。
2. 候选当前 `FilledParent` 仍使用旧 chosen tubes。尚无证据保证该特定 choice 的标架值满足候选。应先提供旧/显式全管比较，或让有限消去目标明确消费显式 actual attachment。不能把显式单管比较悄悄代入旧类型。

下一实质核心证明应是上述实际有限 marked cancellation（先 one-kink，随后相互不交的有限全族），同时保留根外实心环面。它将检验 actual generator 是否真是标准 dotted 1-handle 的零标架 linking circle，并检验 `correctedMark` 能否给完整零标记。所需第一处新结论是具体实际空间间的带标记同胚，而非再假设 framing 或标准性字段。

## 6. Theorem 1.1 仍缺什么，不能用哪些现有结果替代

`CandidateTargets.lean:75–89` 的 setwise pair 命题形状正确，但只是原 raw 模型的未证候选。即使完成上一有限消去测试，还需：实际零标架任意有限树的模型识别；与原文 §3 的有限段 reimbedding/几何控制相接；最后对任意无限树执行 §5–§9 的 design/shrinking，得到保根附着区的 homeomorphism。有限消去并不直接证明任意高度塔或其极限标准。

当前已证的简单连通、普通同伦型、core graph、compact-stage factoring、或 raw C⁰ 四维 atlas，均不推出该 pair homeomorphism；这些结论也没有验证控制端部所需的零标架。原文印刷页 381 明确说零标架是使端部群系统稳定为 `ℤ` 的必要特征，不能以杀灭每个有限 stage 的 π₁ 替代。

最终原题的任意去点流形到实际 Casson 对的构造/实现又是另一核心桥；本报告不以标准化当前抽象商模型取代那项工作。该部分由另一独立审计 `ORIGINAL_SPACE_BRIDGE.md` 处理。

**可执行决策：先固定确切的实际管与修正子标记，再证明脚注 8 的有限 marked cancellation；在该证明完成前，保留 `Candidate` 命名，不对 raw `Limit`、全删边界的 `Interior.Space` 或单凭计数校准后的新名称宣称已建立 Freedman Theorem 1.1。**
