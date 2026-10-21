# 原四维商中的 root boundary 像：独立有界语义审查

**PASS；未发现具体语义缺陷。** 这次装配确实把原 `LevelTree` 的三维 root boundary 商，作为闭子空间嵌入既有四维 `ArbitraryTree.actualRegions T` 的商；并把此前标准 root boundary 商通过同一残余商比较送到该字面边界像。它没有把整个四维商识别为 handle，也没有识别该像为四维商的 topological frontier。

审查源范围：`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_boundary_trace/`，完整读三模块 `CapBoundaryTrace`、`NodeBoundaryTrace`、`BoundaryQuotientEmbedding`，作者 ACK、CP01/CP2 receipts、strict gate 源及既有完整类型/公理日志，并核对必要直接旧定义。复用 [原 residual quotient 审查](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_residual_quotient_semantic_review/REVIEW.md)，未重审其全部已有证明。

| 记录 | full SHA |
| --- | --- |
| Claude CP0+CP1 | `6a85fe6572f0dc2f0897e900adf57ca50715c8b1` |
| Claude CP2 | `f5d4d18b108276843409ccd28b29339b319234e0` |
| handoff | `c90205cffdaad63d05f50131c51a917dc300d2c2` |
| 真正消费的 DS168 | `b487701d38d2d199f666aa6e1a1366cf1fd648ae` |

## PASS：one-cap 逆向是真正几何证明

`CapBoundaryTrace.lean:84` 的完整终端为

```lean
∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (x : CompactHandle m),
  ArbitraryTree.cap sign k m x ∈ boundarySet n ↔
  x ∈ Set.range (cofaceParam m)
```

没有 child-boundary-preserving homeomorphism、normal-preservation 或识别证书作为额外输入。`m = 0` 保留；`n = 0` 时没有 `k : Fin 0`，并未强造 cap。

1. `cap_eq_block` (:59) 把原 `capCoordinates m x` 经原 `localChildCoordinates` 放入原 adjunction child cell，再经 `filledBlock` 和 `finitePair` 送回原 cap。它用原坐标 homeomorphism 的逆律消去，不评估或假定 `Classical.choose` 的具体值。
2. 原 `block_mem_boundary_iff` 排除 parent outer-base 圆（`block_base_lt`），并用原 circle phase 的单位模推出 `localPair` 输出的 normal 在 normal circle。
3. 原 `localPair_mem_boundary_iff` 使用真正的 bidisk homeomorphism `(localPair sign k).symm.trans C` 和 `homeomorph_mem_bidiskBoundary_iff`。这里比较的是**完整边界集合**；没有断言 `localPair` 保持 normal 坐标。直接源码显示该 boundary invariance 经 invariance of domain/ambient interior transfer 证明。
4. 原 `cell_mem_filledBoundary_iff` 对所有闭 child cell 参数成立，seam/corner 包含在内。其 cancellation 公式把 cell normal 判为局部半径；cell 的 base 坐标留在严格较小 disk，故不会把外 base 圆误算成 child normal 条件。
5. `zeroHomeomorph_capCoordinates_snd` (:45) 对所有 `m` 从原 `zeroParentCoordinates` 逆律读回原 normal；`baseRescale m` 只改 base。`capCell_normal` (:69) 给正实比例 `radius / normalRadius`。两半径严格正，因此反算并消去比例，得到 `‖x.2‖ = normalRadius`；原 `cofaceInv` 的逆律给出真实 `cofaceParam m` 的像成员。
6. 正向只调用旧 `cap_cofaceParam` 与 `multiCoface_mem_boundary`。`cap_base_ne` (:109) 从旧 `outer_not_mem_cap` 排除**整个 parent attaching solid torus**，从而得到 `cap_mem_coface_iff` (:119)。未把 child 整个 attaching face 错称在 parent boundary 上：其 normal interior 不满足 coface 条件；其 normal rim 则正常被完整 closed coface range 包含。

直接接口已核对：`ActualMultiChildGluing.localPair_mem_boundary_iff`、`ActualMultiChildInterface.block_mem_boundary_iff`、`ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff` / `cell_mem_filledBoundary_iff`，以及旧 `ActualFiniteCaps.capCoordinates` / `cap` / `outer_not_mem_cap`。这些旧接口没有新 desired-map 假设。

## PASS：原树 all-depth trace 与真实 depth-zero 区别

`NodeBoundaryTrace.nodeEmbedding_mem_boundary_iff` (:46) 沿原 `nodeEmbedding` 递推。第一层用 one-cap boundary iff；更深层用 induction hypothesis 后再用 one-cap coface iff。其 `_of_pos` (:60) 明确要求 `0 < d`。`region_inter_boundary` (:68) 因而正好得到

```lean
region T (d + 1) w ∩ boundarySet (rootN T) =
  Subtype.val '' Set.range (actualPoint T (d + 1) w)
```

旧 `ActualTreeRegions` 定义已经核对：`region` 是原 `nodeEmbedding` 的整个四维 handle range，`nodeEmbedding` 只沿原 `T.children` 和实际 signed cap 复合；`actualPoint` 是这些原 node embeddings 的原 coface 参数点。没有新树、重选几何 region 或忽略原 sign。

depth 0 未偷换：`region_zero_eq_univ` / `region_zero_inter_boundary` (:78/:84) 给四维 root region 的 boundary intersection 为**整个** root boundary；`depth_zero_differs` (:97) 以原 base outer circle、normal `0` 的 attaching 点，严格证明它不属于 depth-zero coface range。这里确实有一个证明的差异见证，而非仅有 failed control。

`forall_level_iff` (:122) 正确消除这项差异。四维 every-level 条件在 `n = 1` 给共同 child；正 depth trace 把两个 boundary 点放进同一 child coface region，再用旧 `rootActualRegions.nested` 放进同一 depth-zero root coface。反向的四维 depth 0 是原 root region `univ`，更深层直接用 coface 代表。空后续层/有限 leaves 允许：every-level 的存在量词在空层自然失败，未假定无限 branch 存在。

## PASS：旧四维 relation 的精确 restriction，及 DS168 实际消费

旧 `NestedDecomposition.Regions` 仍只有 finite compact/nonempty/nested/disjoint region data，没有 shrinking、nullity、point-fibre 或 desired-homeomorphism 字段。其 `Related` 是既有的“相等，或每一深度共享一个 region”。旧 `ActualTreeRegions.actualRegions T` 直接把全部原四维 node region 给入该结构，未由本次商映射的 fibres 反造关系。

`BoundaryQuotientEmbedding.related_iff` (:49) 对 literal root inclusion 给

```lean
(ArbitraryTree.actualRegions T).Related x.val y.val ↔
  (rootActualRegions T).Related x y
```

相等分支用 `Subtype.ext_iff`，共享 region 分支用已证 `forall_level_iff`。两端都是旧 setoid，未替换目标商。

DS168 **已真实消费**：本模块 `import QuotientEmbedding`；`:59` 调 `QuotientEmbedding.descend`，`:67` 调 `isClosedEmbedding_descend`，`:71` 调 `range_descend`。运行脚本把其 read-only object bank 加在既有路径最后；此审查按要求没有重新作宽对象绑定/哈希普查。直接读 DS168 源及作者 gate record：

- `descend` 的函数确实是强制 `Quotient.lift (fun a => Quotient.mk sB (e a))`，连续性由 quotient lift 证明；并非任意选一个同胚。
- injectivity 仅用 exact relation reflection，通过两次 quotient induction 证明。没有假设原 inclusion 的 embedding，更没有假设目标 homeomorphism。
- closed embedding 的额外输入仅为 `[CompactSpace A]` 和 `[T2Space (Quotient sB)]`。实际 source 是原 compact root boundary sphere（`DepthRootLift.compactBoundarySphere` 从 `isClosed_boundarySet` 得到）；实际 target 的 T2 来自旧 compact root handle 上 closed `Related` 的 quotient T2 定理。这里没有从 desired embedding 反求 compactness 或 Hausdorffness。
- `boundaryQuotientMap_mk` (:63) 是 `rfl`：**每一个** root boundary representative 都送到其原值 `y.val` 的旧四维 quotient class。
- `range_boundaryQuotientMap` (:71) 恰为 `(ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T)`。没有把 image 擅自扩大为整个四维 quotient。

DS168 generic helper 未在 Claude scope 重写。DS169 没有 import/call，不计消费；此前 DS167 也未因这次装配自动变成已消费。

## PASS：同一 map 的 branch、完整 attaching 标记与真 homeomorphism

`boundaryQuotientMap_endPoint` (:81) 对**每条原 `TreeBranch T`**，把 root branch endpoint 送到同标签的旧四维 branch endpoint。证明只需 root branchPoint 的每层原 coface range membership 蕴涵四维 node region membership；随后旧 `related_branchPoint_iff` 给 quotient class 相等。没有声称两个分别选择的 ambient branchPoint 相同，也不需要它们相同。

`boundaryQuotientMap_parentOuter` (:95) 是 literal 原 inclusion 的 `rfl` 法则：所有 `p : OuterTorus (rootN T)` 的 `parentOuterN p` 送到旧 `rootOuter T p` 的 class。两种原定义都保留完整闭 normal disk，包括 normal rim；不是只保留 generator circle。旧 `rootOuter_not_mem_limit` 及 `quotient_rootOuter_injective` 也已存在，但本次不需重造它们。

`boundaryQuotientHomeomorph` (:100) 用已证 closed embedding 的 `IsEmbedding.toHomeomorph`，再以 `Homeomorph.setCongr` 改写 range subtype；因此是完整 `≃ₜ`，含两逆与双向连续，目标仅为上述 literal image。其 representative 法则 (:105) 仍是同一 `boundaryQuotientMap` 的原点公式。

`standardBoundaryQuotientHomeomorph` (:111) 的方向正确：旧 `rootQuotientHomeomorph : actual ≃ₜ standard` 的 **symm** 后接 actual boundary-image homeomorphism。两逆和两连续从已有两 homeomorphisms 的 `symm/trans` 继承；没有仅以连续双射冒称 homeomorphism。`:116` 用旧 `rootQuotient_symm_endPoint` 给同 branch 的四维 endpoint；`:123` 用旧 `rootQuotient_parentOuter` 给相同完整 root outer 标记，均是这个同一标准 composite 的法则。

## 既有严格 gate 证据

复用作者官方 Lean **4.35.0** 的已存编译和 gate records，未重放或重编：三新模块 compile logs 均空，receipts 记 exit 0。

| gate | ALL-owned 覆盖 | terminal axiom checks |
| --- | --- | --- |
| CP01 | `CapBoundaryTrace` 9 + `NodeBoundaryTrace` 12 = **21** | 7 |
| CP2 | `BoundaryQuotientEmbedding` **15** | 9 |
| 合计 | **36**（含 generated/private/internal declarations） | **16** |

已读 gate 源码：按实际 module owner 遍历全部 constants；每模块要求非零覆盖；遇非标准依赖、owned axiom、unsafe、partial、implementedBy 均 throw。既有全日志所有项只含 `propext`、`Classical.choice`、`Quot.sound`，最终类型只有原 `T` 和相关 point/branch/mark 参数，无剩余 desired-map、shrinking 或边界几何 certificate 输入。DS168 自身既有 ALL-owned **7** 是独立 supplier 记录，不混算为 Claude 的 36。

作者 controls 的编译失败仅说明所写快捷证明不成立，**未用作反例证明**。上述 depth-zero 的确切差异另有真正 `depth_zero_differs` theorem 支持。

## MISSING / 不可外推的精确界限

- 闭 image `q4 '' boundarySet` 不是已经证明的 `frontier`、manifold boundary 或整个四维商。一个 class 有 boundary representative，不代表其整个四维 ambient fibre 都落在 boundary 内。
- 未证明整个四维 quotient 是 handle、4-ball、Casson handle 标准模型或任何完成后的 Freedman design。这里的“4D quotient”指在原四维 root handle 上既有 Regions quotient，未新增其维数/流形识别定理。
- 未证明 residual 集上的 ambient map、全空间无限 limit homeomorphism、nullity、cellularity、shrinking、near-homeomorphism、指定 longitude 盘、flat cell、designΦ/gaps+、六阶段 control 或 controlled reembedding。
- 未证明 arbitrary Casson-handle standardness、Whitney/DET、proper product 或 Poincaré。旧 raw tower 的 framing 不因本次 boundary-image 比较自动改正。
- 本次不提供新编译、gate replay、宽源码/对象/hash binding 重认证；如请求所定，结论是一次独立有界语义审查，加上复用现有作者官方编译/严格公理记录。

建议接收本次实质装配里程碑，状态为 **peer semantic PASS + author official435/ALL-owned compiled**，保留上述 literal boundary-image 和 quotient-space 界限。本次仅写此 review scope 的 `REVIEW.md/json`；旧数学源码只读，未执行 Git 修改，提交由 root 负责。
