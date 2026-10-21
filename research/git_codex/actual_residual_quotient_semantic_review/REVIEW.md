# Actual residual quotient：独立有界语义审查

日期：2026-10-21。结论：**PASS**。未发现具体数学语义缺口。CP0、CP1、CP2 确实构造了原 signed finite-branching LevelTree 的两套既有非 shrinking decomposition quotients 之间的真正 homeomorphisms，分别作用于 Parameters 和 root BoundarySphere。两方向连续、两逆及 exterior / every-branch endPoint / whole branch-fiber / 完整 outer-attaching 公式均成立于相应的同一个商 homeomorphism。

接受范围是**商空间比较**，不是原 ambient spaces 跨残余集的 homeomorphism，也不证明 decomposition 的 shrinkability、四维 Casson quotient 识别或任意 CH 标准性。

## 标识、协议与审查方法

| 项目 | commit |
|---|---|
| CP0 | `d21fb1838c0fc018b6ca2b83fd4b16fab91dee09` |
| CP1+CP2 | `9b21bb597b99e4a98f0c332e4a859a9ea6a0dc7b` |
| handoff | `08fc8d3e55fbe81544cc52a835d908d57fb8c42c` |
| DS167 supplier（本包未消费） | `7714e7570d6cccbcdebba99fc08576711be67065` |

已读当前 collaboration / milestone-validation 规则、integration 的 `CL-ACTUAL-RESIDUAL-QUOTIENT` 任务契约及当前对应 registry entry。原有限深度和补空间里程碑的先前独立 PASS 保留，不重做其冻结源码、对象或库审计。

本次完整读三新模块 `ResidualRegions`（152 行）、`QuotientComparison`（288 行）、`ResidualQuotient`（326 行），两份作者 receipts、ACK、handoff、两个 ALL-owned gate 源码与已有完整终端类型/公理输出，并阅读必要的直接库定义 `NestedDecomposition`、`QuotientEnds` 及 `ShrinkingEnds.Branch` 的定义。另一路只读审查交叉检查 generic comparison。未编译、未重放 gate、未作广泛库扫描或源码/对象哈希重审；数学源码只读。本次只写入本独占 review scope。

## PASS：确是预先存在的非 shrinking 商

1. [NestedDecomposition.lean:17](/Users/zeng/Lean4D-worktrees/claude/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/NestedDecomposition.lean:17) 的 `Regions` 只有 region、compact、nonempty、nested、same-level disjoint 五个字段。没有 metric、shrinking、nullity、cellularity、recognition 或 desired map 字段。`Branch` 虽复用 `ShrinkingEnds.Branch` 的名称，其定义仅为原 parent 兼容的有限标签序列；没有消费需要 shrinking 字段的 `ShrinkingEnds.Scheme`。
2. 同一旧库中的 `Related x y` 独立定义为
   `x=y ∨ ∀ n, ∃ v, x∈region n v ∧ y∈region n v`；
   `Space = Quotient setoid`、`quotientMap` 也均是预先存在的对象。新 `Comparison` 直接使用这些对象，未将它们重新定义为所求 map 的 fibers 或 preimages。
3. 旧库的 `quotient_branch_fiber` 明确将每个**整个 nested branch intersection** 折成一类；`singleton_off_limit` 则说明 exterior classes 为 singleton。它不要求该 branch intersection 在原 ambient space 是一个点。
4. `QuotientEnds.quotient_region_basis` 的真实输入是 quotient-open neighbourhood 包含该 endPoint，证明使用整块 branch fiber 的 compact nested-neighbourhood 论证。它不含直径衰减前提。新证明只消费该真实接口；没有把“商中一点”误认成“ambient fiber 一点”。

## PASS：同一个原 tree、actual regions 与 strict nesting 的供给

5. [ResidualRegions.lean:47](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient/ResidualRegions.lean:47) 的 `treeParent T n w=(T.children n w).1` 保留原 widths 和原 children equivalence。`TreeBranch T` 就是这个 parent 的旧 Branch 类型。未重标记为另一棵树、只取线性分支或增加 no-leaves 假设。
6. `actualRegions T` 的 region 字面上是 `range(actPath T D w)`；standard 是 `range(stdPath T D w)`。每个具体顶点的 region 通过已有 `basePoint` 参数非空，compactness 来自连续 path 的紧像，nested 来自原 child path 复合。actual same-level disjointness 将**同一个 `designMap T D`** 作用在潜在交点上，由两个 setwise image laws 送入不交的标准 regions；未把 actual disjointness 留作输入。
7. actual/standard `limitSet` 与既有 `actualEnds/standardEnds` 为定义相等。`rootCoface_branchFiber` 用 rootCoface injectivity 的 image/intersection 交换及已证 `actualPoint_eq`，将 actual branch fiber 与
   `⋂ n, range(actualPoint T n (b n))`
   严格绑定。`actualPoint` 保持为原 `nodeEmbedding(cofaceParam)`，而不是用 stdPath 重新定义的替代物。
8. standard strict nesting 不是由 plain nesting 冒充：`stdPattern_interior` 先把 successor tube 放进 `stdPath_parent '' interiorP`，既有三维 invariance-of-domain 定理证明该像在 Parameters 中开，故落在 parent range 的 interior。actual strict nesting 用同一 `designMap T(n+1)` 的 child 和 parent 两条 setwise law，以及 homeomorphism 的 `image_interior`，从标准 strict nesting 拉回。
9. root 两套 `Regions` 同样使用 `range(actualPoint)`、`range(standardPoint)`，compact/nonempty 全有实际证明；nested 从参数 region 取 rootCoface image；disjoint 从 rootCoface injectivity 传递。limitSet 与原 rootActualEnds/rootStdEnds 定义相等，root branchFiber 也直接是原 nodeEmbedding coface regions 的逐层交。

## PASS：generic Comparison 没有隐藏的欲证结论

10. [QuotientComparison.lean:45](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient/QuotientComparison.lean:45) 的 `Comparison` 输入是两套 same-parent `Regions`、此前已证的有限 `SupportedFamily`、其 A/S 与各层 region union 的相等、每个 `d≤D` same-label setwise law，以及两侧 strict nesting。没有商 homeomorphism、ambient residual extension、shrinking 或 nullity 字段。generic 最终 theorem 只另要求 X、Y 的 T2 实例；实际 Parameters/root BoundarySphere 已具备这些实例。
11. `branchA` 使用旧 `exists_unique_branch` 选择原 residual 点的唯一 branch。该 unique branch 只依赖原 finite incidence、nesting 和 disjointness。选择不假设 branch fiber 为 singleton，也不选择一个连续的 ambient representative family。

## PASS：Quotient.lift、end 连续性与真正双向 homeomorphism

12. `fwdFun` 对 residual 点给目标商的同 branch `endPoint`，对 exterior 点给已证 exteriorHomeomorph 的目标 quotient class。两种公式先在原 ambient X 上定义，值域已经是目标**商空间**；这不是原 ambient Y 上 residual-point map。
13. `fwdFun_respects` 尊重旧 `Related`。对非 equality 的 related pair，二者都属于 limitSet；它们每层共同 region 的 label 与第一个点的 branch label 由 same-level disjointness 相等，因此第二个点也落在同一 branch fiber。`branchA_unique` 消除 choice，最终目标 endPoint 相同。这是 `Quotient.lift` 的真实 well-definedness 证明。
14. **exterior 连续性**：某点在 finite D 逃逸后，closed A_D 的开补上 `fwdFun` 局部等于 `quotientMap ∘ G D`，故连续。没有未经证明地将补空间映射延伸到 residual set。
15. **residual/end 连续性**：[QuotientComparison.lean:133](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient/QuotientComparison.lean:133) 对目标 endPoint 的任意商开邻域 U，用旧 `quotient_region_basis` 找到同 branch 的目标 finite region n，其全部 quotient image 包含于 U。源 residual 点在其 branch 的 n+1 region 内；source strict nesting 给出该点在 source region n 的真正 ambient interior 中。该开邻域中：
   - residual 点的 branch 在层 n 的 label 由 same-level disjointness 保持，其目标 endPoint 有代表落在目标 region n；
   - exterior 点取 `max(escapeDepth,n)`，既保证已逃逸，又允许调用 depth-n setwise law，故其目标 quotient class 也在 U。
   
   因而在 residual 点是完整的 ambient-to-quotient 连续性，随后才用 quotient topology 的 `continuous_fwdFun.quotient_lift` 得商上连续性。没有只证明 endSet 相对连续，也没有假设连续选取 ambient residual representatives。
16. `reverseFamily` 将 finite maps 取逆、交换 A/S；其 support 从已证 forward stabilization 推得。`reverse` 交换两套 Regions 与 strictA/strictS，same-label inverse image 用 homeomorphism `symm_image_image`。所以逆比较的全部输入也已供应。
17. `left_inv_mk` 与 `right_inv_mk` 对 residual representatives 用同 branch endPoint law 及旧 quotient-fiber relation；对 exterior representatives 选同一 finite escape D，并证明有限 map 的像/逆像已在相反侧 D 逃逸，最后用同一个 `G D` 两逆。通过 Quotient.inductionOn 扩及全部 classes。
18. [QuotientComparison.lean:246](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient/QuotientComparison.lean:246) 的 `quotientHomeomorph` 显式填写两逆与两连续 fields，inverse 就是 reversed comparison 的 `toQuot`。并非裸双射、continuous bijection 的未经证明提升，或两张互不对应的 maps。generic 同时导出 exterior/endPoint/whole branch-fiber 以及 inverse exterior/endPoint formulas。

## PASS：参数、root terminals 与同一 map 的完整附着公式

19. `designComparison T` 的 hA/hS 是原 tube-union 的定义相等，setwise 逐项取已证 `designMap_design`，strict 两侧取第 8 项真实定理。故
   `designQuotientHomeomorph T : actualRegions.Space ≃ₜ standardRegions.Space`
   对每个原 T 无额外几何假设。其 exterior、every-branch endPoint、whole-fiber 及 inverse laws 都是同一个 generic homeomorphism 的 instances。
20. `designQuotient_outer` 使用此前已证整个 boundaryP 的 exterior membership 和 exterior map 的逐点固定，得到同一商 homeomorphism 对原 outer quotient class 的精确公式，未退化为仅保 generator 或集合像。
21. **root strict nesting 的新几何步骤真实。** `sphereParam` 在整个 boundary sphere 有总定义，但只在 `innerSphere={‖base‖<outerRadius}` 上声称连续；该处 boundarySet 的另一选项迫使 normal norm 等于正的 normalRadius，故 arg 的非零连续性合法。`rootCoface_sphereParam` 与 `sphereParam_rootCoface` 给互逆公式。`isOpen_rootCoface_image` 把 U⊆interiorP 的开像精确表示为 `innerSphere ∩ sphereParam⁻¹(U)`，因此在整个 boundary sphere 开。由它和参数 open-image lemma 得标准 root strict nesting，再用**同一个 `rootMap(n+1)`** 的 child/parent setwise laws 拉回 actual strict nesting。未误把 coface 中相对开直接等同于 sphere 中开。
22. `rootComparison` 每个字段都由旧 `rootFamily`、rootMap_setwise 和真实 root strict nesting供给；regions 仍是原 nodeEmbedding cofaces。由同一 generic lemma 得真正
   `rootQuotientHomeomorph : rootActualRegions.Space ≃ₜ rootStdRegions.Space`，
   并保留 exterior、每个原 branch endPoint、whole branch fiber 和 inverse endPoint laws。root 没单列 `symm_exterior` wrapper，但 generic `Comparison.quotientHomeomorph_symm_exterior` 可直接对 rootComparison 实例化；两连续两逆已在 homeomorphism 中，故不构成数学缺律。
23. `rootQuotient_attach` 使用**完整** `‖base‖=outerRadius` attaching solid torus 的已证 exterior membership 和同一 root exterior map 的逐点固定，得到
   `Q(q_actual x)=q_standard x`。
   `rootQuotient_parentOuter` 量化每个原 `OuterTorus` 参数，其 normal 分量为任意闭 disk 点、normal rim 也包含，故不是只在两面二维 seam 上成立。
24. `rootQuotient_coface` 的精确签名是对 `a : actualExterior T` 给原 rootCoface 下参数**exterior** map 的 transport quotient formula。残余 branch classes 由上述 endPoint / whole-fiber laws 另外控制。该 theorem 没有构造完整“parameter quotient → root quotient”的 conjugacy map，也没声称在 ambient residual points 上取值；这项类型界限应在引用时保留。

## PASS：empty levels / leaves / zero-level

旧 Regions 的 nonempty 字段量化实际存在的 finite vertices，不强迫每层有 vertex。空层之后原 children incidence 使后层仍空；limitSet 为空、branch 类型为空，endPoint 全称律相应为空量词。外部比较依旧覆盖其全部定义域；新证明不调用一个无条件存在的 branch。

无穷 branch 的 nonempty fiber 来自嵌套非空 compact regions 与 T2，允许非退化 continuum。generic choice 只在已证 x∈limitSet 的分支中发生。参数 depth 0 是整个 Parameters；root depth 0 是整个 coface，root attaching seam 不能统一称在 depth-zero tube 外。outer/attach formulas 复用旧补空间 theorem 的 depth-one escape，未犯这一错误。所有 `rootN=0` 的 radius 分母仍由对任意自然数成立的 `outerRadius_pos` 保证合法。

## 贡献归属：DS167 **未消费**

这项结论要精确记录。DS167 的 `7714e7570d6cccbcdebba99fc08576711be67065` 提供 `NestedQuotientExterior`，即旧 quotient 在 exterior 部分的 restriction helper。当前三新模块的直接 import 链为：
`ResidualQuotient → QuotientComparison → ResidualRegions → {DesignComplement, 旧 QuotientEnds}`。

新包没有导入 `NestedQuotientExterior`，也未调用其声明。作者 CP0/CP12 receipts 和 handoff 均明确说明不需要/未使用 DS167 helper；integration supplier 记录亦保留 queued、未消费状态。本报告据此记为 **NOT_CONSUMED**，不归功为已接通的 dependency，也不把 helper 的 author-compiled 状态自动升级为本次 accepted producer。

当前作者确实复用了旧 `NestedDecomposition` / `QuotientEnds` 和已证 actual-depth / complement family；新做的是直接 Quotient.lift 比较、end 连续性及 actual/root instances。它没有重写旧 quotient-end 基础，也没有重新实现 DS167 的 exterior-restriction homeomorphism。DS167 的独立结果保持其原有归属与状态。

## 既有官方编译与 ALL-owned 门禁

按当前 milestone-validation 协议，本次复用真实作者编译/门禁记录，不重编冻结依赖或启动重复 hash 审计。

| gate | owned modules | count |
|---|---|---:|
| CP0 | ResidualRegions | 24 |
| CP1+CP2 | QuotientComparison 64 + ResidualQuotient 54 | 118 |
| 合计 | 三新模块 | **142** |

两个 gate 源码均遍历 owned modules 的全部 declarations，检查传递 axioms 仅属于 `propext / Classical.choice / Quot.sound`，并对 owned axiom、unsafe、partial、implementedBy 抛错、要求非零 module coverage。已有输出与上述 counts 一致；5 个 CP0 及 11 个 CP12 terminal axiom checks 均为标准三公理。完整 printed terminal types 确认实际最终 parameter/root theorems 无额外 shrinking、desired-map 或几何 certificate 参数。

receipts 报告官方 Lean 4.35.0 三源码编译 exit 0、空日志，gate 成功。本次读其实际 gate 源码/日志和终端类型，不重跑、不重新认证源码–对象–环境绑定。failed-shortcut controls 只作误用提示；未将其编译失败当数学反例。

## MISSING / 不可从本包推出的结论

以下是范围边界，不是 CP0–CP2 范围内的缺陷：

- **MISSING-AMBIENT：** 商 homeomorphism 不是原 Parameters 或 root BoundarySphere 上跨 residual sets 的 ambient homeomorphism；没有连续 ambient representative choice 或其延拓。
- **MISSING-SHRINKING：** 没有 nullity、cellularity、point fibers、Edwards/Bing shrinkability、near-homeomorphism 或 approximation-by-homeomorphisms 结论。严格嵌套与商中 endPoint 不推出这些。
- **MISSING-COMPLETED-4D-DESIGN：** 没有识别此 boundary-coface quotient 为完整 Freedman α/β、gaps⁺、completed design 或四维 Casson-handle quotient，也不提供六阶段 mitosis/control、physical-boundary/4D bridge。
- **MISSING-CH-DET-PRODUCT：** 不推出任意 CH 标准性、Whitney/DET、proper h-cobordism product 或 Poincaré。
- **MISSING-DS167-CONSUMER：** 本包没有消费 DS167 `NestedQuotientExterior`；它并不是这里已闭合的 supplier edge，且当前证明并不需要该 edge。
- **MISSING-NEW-RUNTIME-CERTIFICATION：** 本次没有 fresh compilation、gate replay 或广泛 source/object/hash certification；既有官方435记录被明确复用。

**处置：** 接受为原 boundary-coattaching design 的重大非 shrinking 商比较里程碑；后续只能依精确类型消费其商 homeomorphisms 与 exterior/end/outer formulas，不将“商比较”升级为“ambient 收缩/任意 CH 标准化”。

