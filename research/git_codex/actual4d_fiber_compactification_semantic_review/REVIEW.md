# Actual 4D fibre compactification：唯一装配语义审查

**PASS；未发现具体语义缺陷。** 本包证明原四维 Regions 商的 whole-fibre boundary trace、边界像的精确逆像、真正 open-piece homeomorphism，以及每个给定 ambient open set 内的 fibre inclusion nullhomotopy。CP2b 的 source 是固定原 corrected BlockUnion homeomorphism 的真实逆像子空间。没有把这些结论提升为 intrinsic fibre contractibility、cellularity、target manifold 或整个四维商的识别。

本次是一次有界 assembled source/type review，不是 human-expert certification。完整读唯一契约 [BRIEF.md](/Users/zeng/Lean4D-worktrees/integration/coord/dispatch/claude-actual-4d-fiber-compactification/BRIEF.md)，三个新模块、三份 receipts、strict gate 源和已有全类型/公理输出，及必要 canonical / DS167 direct APIs。复用此前原 boundary-trace / residual quotient 审查，不审 carrier 或 native classifier，不阻作者下一任务。没有编译、gate replay、数学修改或 Git 修改。

| 包 | full SHA |
| --- | --- |
| CP0–CP2 | `54421ae9cde8f997d33a561185b2b8f3fff7e89f` |
| CP3 | `0e2e31535d8492b843753ab9b12904fa38b4b23c` |
| CP2b | `c2908c56517f5eb490b0852e530b0c23ec44fc22` |
| 实际消费 DS167 | `7714e7570d6cccbcdebba99fc08576711be67065` |

## 原对象和 CP0 / CP1

这里 `H = ArbitraryTree.RootHandle T`；`S = ArbitraryTree.actualRegions T` 是 canonical **全部四维 node handle ranges**，`Sb = ActualResidualQuotient.rootActualRegions T` 是三维 root boundary 的原 coface regions，`B = boundarySet (rootN T)`，`q = S.quotientMap`，`L = S.limitSet`。新结果的四维对象均明确 qualified，未误用参数空间中的同名 actualRegions。

canonical `ActualTreeRegions` 中 `nodeEmbedding` 只沿原 `T.children` 和原 signed cap 递推；`region` 是其整个 range，`NodeHandle` 是对应原 kink count 的两个闭复圆盘乘积。canonical `NestedDecomposition.Regions` 只有 finite compact/nonempty/nested/disjoint data，`Related` 仍为“相等或每深度共享 region”；没有 shrinking、singleton-fibre 或 desired quotient-map 字段。

1. **`FiberBoundaryTrace.val_image_branchFiber` (:56)** 对每条原 branch 精确证明

   ```lean
   Subtype.val '' Sb.branchFiber b = S.branchFiber b ∩ B
   ```

   正向每层原 coface point 确属对应四维 node region。反向对每个正深度调用冻结的 `mem_range_actualPoint_of_region`；depth 0 不套用假的 slice 公式，而由同 branch 的 depth 1 coface membership 经 `Sb.nested` 和 `b.property 0` 补回。这保留原四维 root region 与三维 root coface region 的零层差异。
2. **`:77` 的 nonempty** 来自旧 `Sb.nonempty_branchFiber b` 经上式取 image。因此是四维 fibre 的 boundary 部分非空；没有假设或证明整个四维 fibre 都在 B 内。
3. **`:83` 的 limit trace** 是 `Subtype.val '' Sb.limitSet = L ∩ B`，使用先前已证 `forall_level_iff` 作用于同一点两次。没有交换未经控制的无限 image/intersection。
4. **`:106` 的 `q '' L ⊆ q '' B`** 使用旧 `exists_unique_branch` 得原 x 的 branch，再取上述 boundary resident；旧 `related_branchPoint_iff` / transitivity 证明二者同 class。没有要求其 ambient representatives 相同或 whole fibre 位于 boundary。
5. **`:123` 的精确逆像** 是

   ```lean
   q ⁻¹' (q '' B) = B ∪ L
   ```

   对 `x∉L`，旧 `singleton_off_limit` 将任何 boundary representative 强制为 x；对 `x∈L`，由上一项得到 boundary representative。保留 L，未错误缩成 B。
6. **`:141–166` 的 open pieces** 正是 `V=(B∪L)ᶜ` 与 `Y=(q''B)ᶜ`。`q '' V = Y` 反向用真正 quotient representative；`openPiece_singleton` 对 V 上的 fibre 用旧 singleton law。`:237/:241` 分别由 B/L 闭与 q(B) compact/closed 证明开放性，没有假定 V 或 Y compact，也没有宣称所有这样的 open piece 都非 compact。

空后续层、有限终止树和 empty limit 均未被排除；有 branch 的 theorem 只量化实际存在的 compatible branch，every-level 存在量词在空层自然失败。所有 branch fibre 的非空性仍来自紧性与 nesting，而非 shrinking。

## DS167 的真实消费与双向连续

`FiberBoundaryTrace` literal `import NestedQuotientExterior`，`:173–218` 实际调用固定 DS167 的 `exterior`、`quotientExterior`、`exteriorHomeomorph`、`exteriorHomeomorph_apply`、其 `.symm` 和双向连续性。其只读 bank 在 `compile-fc.sh` 的既有路径末尾。此审查不重作 source/object/hash rebinding 或 runtime gate。

直接读 DS167 source：它用旧 nonshrinking Regions，`exterior = H\L`，`quotientExterior = S.Space\S.endSet`，`S.endSet = q''L`。map 确为原 q 的限制；singleton-off-limit 给注入，quotient representative 给满射。限制 map 的 closedness 来自 compact ambient H 上 q 的 closedness 和相对闭集计算，**不是**假设 open exterior compact。由此生产真正 homeomorphism，无 desired equivalence 输入。

本包 `openPieceHomeomorph` (:184) 的 forward map literal 为 `x↦q x.val`。inverse 将 `y∈Y` 纳入 DS167 quotient exterior，以 DS167 inverse 取其 ambient representative，再用精确 preimage 公式证明该 representative 也在 V 中。`q''L⊆q''B` 正好供给 `Y⊆quotientExterior`。

两逆分别以 DS167 的 `symm_apply_apply` / `apply_symm_apply` 证明；forward 连续来自原 q，inverse 连续是实际 subtype inclusion → DS167 continuous inverse → ambient subtype 的复合。没有仅凭 continuous bijection 冒称 homeomorphism。`:221/:225/:233` 对同一对象给 forward、原 representative 的 inverse 及 inverse 值的 q-class 公式。

**归属变化明确：DS167 在此前 residual quotient CP12 未消费；在此包现已真实消费。** 两个历史状态不互相覆盖。DS167 本身的既有 official435/ALL14 记录单独复用，不混算为 Claude 的新 83 个 owned declarations。

## CP3：原 region 收缩及每个给定 U 的 inclusion nullhomotopy

1. **`FiberContraction.contractMap` (:60)** 在原 `CompactHandle k` 两个闭圆盘上同时做 `(1-t)•coordinate`，t 属完整闭 unit interval。`scale_mem` 用 `0≤1-t≤1` 与原 disk norm bound，证明每个时刻仍在两个原闭盘；joint continuity (:63) 和 t=0 identity / t=1 original centre (:70/:73) 均有明确证明。没有 contractibility certificate 输入。
2. **`nodeCoordinates` (:88)** 是原 `isClosedEmbedding_nodeEmbedding` 对其整个 range 的 homeomorphism 之 inverse。`:91` 证明送回原 `nodeEmbedding` 后恰等于原点。它包括 region 的全部边界点，不依赖 region interior 或额外 smooth/normal-form 假设。
3. **`regionContraction` (:98)** 的实际公式是

   ```lean
   (t,x) ↦ nodeEmbedding T n v
     (contractMap _ (t, nodeCoordinates T n v ⟨x.val,hA x.property⟩))
   ```

   输入只是给定 open U、整个原 region 位于 U 的 `hreg`，及 A 位于该 region 的 `hA`。每时刻经同一原 nodeEmbedding 回到同一整个 region，因此确在 U 内；连续性、inclusion endpoint 和 constant endpoint 都直接证明。常值是原 node handle centre 的 nodeEmbedding image。
4. **`:128` 的 branch theorem** 对**每个**给定 `U : Opens H` 和 whole-fibre containment `S.branchFiber b⊆U`，从 canonical `QuotientEnds.exists_region_subset_of_open` 得同 branch 的一个**整个** finite region 位于 U，再调用上述 homotopy。直接旧证明只用 compact nested closed regions 的 directed-family argument，不需 strict nesting、diameter decay、ambient point fibre 或 neighbourhood certificate。终端输出 n、whole-region containment 和该 whole-fibre inclusion 的 Nullhomotopic；没有残留 hreg 输入。
5. **`:143` 的每个 quotient fibre 分类** 使用真正的 `Quotient.exists_rep z`。代表在 L 外时由旧 singleton-off-limit 得 exact singleton；在 L 内时由旧 unique branch 和 `quotient_branch_fiber` 得 exact whole branch fibre。`quotientFiber` (:139) 本身就是旧 `q x=z` 的字面集合，没有由答案映射反造 decomposition。
6. **`:166` 对 EVERY z / EVERY U**：singleton 情况将 literal inclusion 证明为 U 中常值；branch 情况由 given whole-fibre containment 得 whole region⊆U，再生产同一 explicit homotopy。没有假定想要的 nullhomotopy，也没有只处理选定 branch 或只处理 q 的某个子集。

直接核对 Mathlib：`ContinuousMap.Homotopy` 是 `C(I×A,U)` 连同两个端点等式；`Nullhomotopic f` 是存在 U 中常值点及到其的 homotopy。本包对应的是**A→U 的 inclusion**。路径可离开 branch fibre，常值点也不要求在 fibre 中，所以该证明不能被读成 `ContractibleSpace (branchFiber b)`。whole finite region 也没有被证明为 fibre 的 open neighbourhood；本包不生产“较小 ambient open neighbourhood 自身在 U 中收缩”的额外结论。无需确认全库是否存在某个 CellLike 名称，透明 quantified theorem 已精确表达实际已证强度。

## CP2b：固定原 BlockUnion 的真正逆像子空间

直接核对 canonical `InfiniteCorrectedBlockQuotient`：`BlockUnion T` 是原 corrected edge relation 的 countable block sum quotient，`InfiniteCorrected.homeomorph T` 的目标为旧 `Complement T=H\L`；该 old homeomorphism 由原 evaluation、原 relation exactness/quotient topology 得到，不是本包新设的识别输入。其原 block formula 是 `homeomorph(blockIn d v p)=nodeBlock d v p`。

`BlockInterior.blockInterior` (:41) 要求该**固定旧 homeomorphism** 的 ambient value 不在 B 中；值本已在 H\L。`:46` 因而真证其等于该原 map 的 `V` 逆像。没有把整个 BlockUnion 改名为 interior，也没有把 V 偷换为旧 H\L。

`blockInteriorHomeomorph` (:64) 将该实际 subspace 经旧 homeomorphism 限制到 V，再接本包的 openPieceHomeomorph；inverse 反向复合两个原 inverse。source membership、两逆和双向连续都有源码证明。`:103` 的 forward 值是旧 homeomorphism 值的四维 q-class。

`:110` 的原 block 公式严格量化 `hp : blockIn T d v p ∈ blockInterior T`，其值才是 `q(nodeBlock T d v p)`；`:117` 证明 hp 正等价于该原 nodeBlock point 离开 B。并未无条件声称每个 old block point 都在 Y 内；完整 root attaching boundary 标记在此 open-piece restriction 中被删去。没有 whole BlockUnion≃Y 或 BlockUnion≃ℝ⁴ 的结论。

## 作者官方编译 / ALL-owned 记录

三新模块既有 compile logs 均空，receipts 记 official Lean4.35.0 exit0。未重编或重播。

| 作者 gate | 逐 owner 全覆盖 | terminal types | terminal axiom checks |
| --- | ---: | ---: | ---: |
| CP02 / FiberBoundaryTrace | 31 | 11 | 7 |
| CP3 / FiberContraction | 36 | 6 | 5 |
| CP2b / BlockInterior | 16 | 6 | 3 |
| 总计 | **83** | **23** | **15** |

已读 gate 源：按真实 module owner 枚举所有 constants，含 private/generated/internal；每模块检查非零覆盖；owned axiom、unsafe、partial、implementedBy、非标准传递公理均 throw。现有完整日志 83 项公理集均为标准 `{propext,Classical.choice,Quot.sound}` 的子集（两个 generated inclusion proof 项为空集），所有打印终端公理也在 allowlist 内。最终实际 theorem 没有 desired map/contractibility/shrinking 输入；U 的 whole-fibre containment 是所请求结论的正确量词条件。

作者失败 shortcut controls 仅记录其特定快捷项不成立；没有用作 whole fibre 非 boundary、open piece 非 compact、intrinsic noncontractibility 或 whole BlockUnion 不同胚的证明。本审查不据 controls 推出任何反例。

## MISSING / 不可外推

- 未证 whole four-dimensional branch fibre⊆B；只证其 boundary intersection 精确且非空。
- 未证 intrinsic branch-fibre contractibility、ambient cellularity、可收缩的较小 open neighbourhood、shrinkability、cell-like approximation 或 near-homeomorphism。
- 未证 q(B) 为 quotient 的 topological frontier/manifold boundary；未识别整个四维 quotient 为 handle、ball 或 manifold。
- 未识别 whole BlockUnion 或 blockInterior 为标准 ℝ⁴/open handle；原 block formula 只在明确的 off-boundary subspace 成员上使用。
- 未证完整 radial design/gaps+、六阶段 control、controlled reembedding、old raw preferred-framing equivalence、arbitrary Casson standardness、Whitney/DET、same-W proper product 或原 Poincaré。
- 本次复用作者官方编译与严格门禁；没有新 runtime/source-object/hash binding 重认证、完整 clean build 或 human-expert 语义认证。

建议接收此原四维 compactification 数据的实质装配，保持 **peer semantic PASS + author official435/ALL83 evidence** 的精确状态。只写本新 review scope 的 `REVIEW.md/json`；数学源码只读，Git 提交由 root 负责。
