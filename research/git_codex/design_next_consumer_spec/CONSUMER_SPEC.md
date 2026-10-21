# 下一个真实 consumer：原 4D node regions 的完整 boundary trace 与 quotient boundary image

日期：2026-10-21。结论：当前 3D 边界树的有限族、残余集补空间及非 shrinking 商比较都已完成；**第一个尚缺、可用现成对象精确派发的 3D→4D 几何桥，是原 cap/nodeEmbedding 的反向 boundary trace**。正向“coface 点在 root boundary”已有；尚未接通的是：原 4D node region 在 root boundary 上是否恰好只有该节点原 coface。这一反向排除律供给旧商关系的精确 reflection，随后即可把已完成的 root boundary quotient 闭嵌入旧 4D `actualRegions.Space`。

这是真正连接原 4D 对象的局部里程碑。它不等于已构造 Freedman 的完整 `Φ / gaps⁺`，也不提供 controlled reembedding 或 CH 标准性。

## 原文源据与精确差别

本次只读本地 [Freedman1982 原文](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt)，未扫库或重审冻结对象。相关段落：

| 原文页 | 本地行起点 | 对当前工作的意义 |
|---|---:|---|
| 394–395 | 1577 / 1640 附近 | 3D defining tori `X_n` 是 4D handles/slices `W_n` 的完整 attaching trace；`Wh^4=⋂W_n`，`K_Q=H/Wh^4`。仅有边界 tori 商不自动给出 4D 商。 |
| 396 | 1661 附近 | 原文 frontier quotient 公式把 4D compactification 的正 frontier 与 3D Whitehead decomposition quotient 联系起来。这是本桥的直接 consumer 动机。 |
| 393、396–397 | 1552 / 1673 | Theorem 5.1 还需要六阶段塔中的受控 S–B handle embedding、完整 attaching region、首四阶段 spine 保持以及逐层小球控制；现有 3D 结果没有供给这些。 |
| 398–403 | 1735–2007 | 真正 design 依赖 `S(Q)` 的 τ-labelled 六阶段 bookkeeping、Cantor 索引 nested frontiers、径向相干 `solid torus × interval` 的 4D defining sequence、删除 middle-third boxes 后的 A，以及一侧 regular-neighborhood pieces 的嵌入。单个原 `LevelTree T` 的 3D 商不能冒充这一整套 `Φ`。 |
| 405–406、409、412 | 2020 / 2060 / 2219 / 2297 | `gaps⁺` 还涉及实际 `g:Φ→CH`、补空间 component closures、threaded disks 和几何 nullity/collar；目前不能直接进入 ABH/DET。 |

原文的“标准 slice / smooth isotopy / frontier”资格不会仅由下面的 quotient boundary-image theorem 自动取得。本次目标刻意使用已经存在的旧 4D quotient，输出**闭 image**，尚不称它为 topological frontier 或完整 `K_Q / Φ`。

## 对象清单：全部为现成原对象

- 原 tree：`Poincare4D.FiniteBranchingPlumbingTower.LevelTree`。
- 4D parent/child：`Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle n` 与
  `ArbitraryTree.cap sign k m : C(CompactHandle m, CompactHandle n)`。
- 原 4D tree region：
  `Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions T`，
  region 是 `range(nodeEmbedding T d w)`，承载空间是 `ArbitraryTree.RootHandle T`。它是已存在的非 shrinking `CassonDecompositionEnds.Regions`，不是本次按所求 map 新造的 quotient。
- 原 boundary：
  `Poincare4D.ActualSignedRamifiedDesignBridge.boundarySet n`
  定义于 [ActualSignedCofaceContract.lean:42](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_signed_ramified_design_bridge/ActualSignedCofaceContract.lean:42)：
  `‖base‖=outerRadius n ∨ ‖normal‖=normalRadius`；
  `BoundarySphere n` 是该集合的 subtype。
- 原 coface：同 namespace `cofaceParam n`，Angle 是 original normal circle，整个闭参数 disk 是缩放后的 base disk。`range(cofaceParam m)` 等价于 child normal 在 normal circle；它包含 child attaching seam 的 normal rim，绝不能加“base 严格内部”来删掉 corner。
- 已完成 root 3D quotient：
  `Poincare4D.ActualResidualQuotient.rootActualRegions T` /
  `rootStdRegions T`，
  regions 分别是 `range(actualPoint)` /
  `range(standardPoint)`；`actualPoint` 字面上包装原
  `nodeEmbedding(cofaceParam)`。

已核实的来源 SHA：

| 输入 | 真实 SHA |
|---|---|
| 旧 actual 4D regions、`InfiniteCorrectedBlockQuotient` 源 | `611ef5cffea2c42b666ac9d690cf3b0d47e70126` 保存基线（对这两个具体文件做 last-change 查询） |
| actual FullProduct | `adad090dbf3356714f7e910651fefdab823f92a1` |
| finite root family | `f792ba63282dde6a5031d180fc1fa35274551290` |
| actual complement | `59697c699969780cb8e2b697ed09e6caa29b8bc4` |
| nonshrinking root quotient comparison | `9b21bb597b99e4a98f0c332e4a859a9ea6a0dc7b` |
| finite whole 4D filling / boundary extension | `d3689ad25df8ecb85cb74b9d818c76d4b48a41e5` |

最后一项说明有限 boundary homeomorphism 的整块 4D extension 已经有真实 supplier；**不应重复派发“把某个 S³ homeomorphism 延到 B⁴”**。它的 boundary restriction 并不自动给出下面的原 cap 反向 trace，故不能当成此桥的替代证明。

## Claude 困难模块：one-cap reverse trace → 全树 trace → 旧 4D quotient 的 boundary image

以下目标的精确 quantified Props 已由官方 Lean 4.35.0 signature-only probe 成功检查。它们仍是待证明目标，不是已证定理；probe 没有 `sorry`、新 axiom 或把这些目标当作产出 homeomorphism 的输入。

### A. one-cap iff：完整 child point、任意父分支数与 child kink count

建议 theorem 名 `cap_mem_boundary_iff_coface`：

```lean
∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
  (x : Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle m),
  Poincare4D.CassonDesignRealization.ArbitraryTree.cap sign k m x ∈
      Poincare4D.ActualSignedRamifiedDesignBridge.boundarySet n ↔
  x ∈ Set.range
      (Poincare4D.ActualSignedRamifiedDesignBridge.cofaceParam m)
```

可同时导出 target-coface preimage 版本：

```lean
cap sign k m x ∈ Set.range (cofaceParam n) ↔
  x ∈ Set.range (cofaceParam m)
```

两者的 target 关系用 parent coface normal-characterization 和
`outer_not_mem_cap` / 真实 block base bound 处理，不能假设 boundary-preserving cap。

**已证正向只复用：**
`ActualMultiChildFramed.cap_cofaceParam`
及 `ActualMultiChildFramed.multiCoface_mem_boundary`。
不重新做 sign-one ψ、zero framing、normal parametrization 或 positive product。

**逆向的现有直接 API 路线：**

1. 令
   `p = localChildCoordinates sign k (ArbitraryTree.capCoordinates m x)`。
   由 `filledBlock_child` 和 homeomorphism 两逆，将实际 cap 改写成
   `finitePair sign (filledBlock sign k (adjunctionCell _ _ p))`。
2. 已证
   `ActualMultiChildFramed.block_mem_boundary_iff`
   把 parent boundary membership 变成 `localPair` 输出 normal norm = normalRadius。
3. **不要假定 `localPair` 直接保持 normal 坐标。**
   它定义为 `arbitraryRadiusMarkedPair`，含 radius change 和 chosen finite marked pair。将
   `SingleKinkCancellation.cancellation …` 的逆与该同一个 localPair 复合，得到两个正半径 bidisks 之间的真实 homeomorphism。
   已证
   `ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff`
   把 localPair 的 normal-edge（因而 bidisk-boundary）membership 拉回 cancellation boundary。
4. 已证
   `ActualFilledCutBallBoundary.cell_mem_filledBoundary_iff`
   对**整个闭 child handle**给出 `‖p.2‖=r`，包括 seam 与 corner。该定理不要求 child base 在 interior。
5. `localChildCoordinates` 的 normal 是
   `(r/normalRadius) • x.2`；`capCoordinates m` 中
   `baseRescale m` 不改 normal。
   原 `childPoint_mem_boundary_iff` 的现成 whole-child proof 已有这一正比例消去的模式（其 n=1,m=0 版本不应误称已覆盖任意 n,m）。
   消去两个正半径，得到 `‖x.2‖=normalRadius`，再用已有 `cofaceMap/cofaceInv` 得 range coface。

这条路线只消费真实已有 homeomorphisms 和已证 boundary invariance，不输入一个新“boundary-preserving homeomorphism certificate”。

### B. 全树 iff 与 d=0 陷阱

建议 theorem 名 `nodeEmbedding_mem_boundary_iff_coface`：

```lean
∀ (T : LevelTree) (d : ℕ) (_hd : 0 < d) (w : Vertex T d)
  (x : CompactHandle (T.kinkCount d w)),
  ArbitraryTree.nodeEmbedding T d w x ∈ boundarySet (rootN T) ↔
  x ∈ Set.range (cofaceParam (T.kinkCount d w))
```

**必须保留 `0<d`。** d=0 的 nodeEmbedding 是 identity，boundarySet 包含整个 attaching solid torus，明显比 coface 大；无条件 all-d iff 是错误目标。

适于归纳的 stronger intermediate 是“原 nodeEmbedding 对 root coface 的 preimage 恰为 node coface”，这个 coface-to-coface 版本可覆盖 d=0；再在 d≥1 用一层 cap 排除 parent attaching-only 部分。

得到 full region trace（d>0）：

```lean
Subtype.val ⁻¹' (ArbitraryTree.actualRegions T).region d w =
  (ActualResidualQuotient.rootActualRegions T).region d w
```

此处 `Subtype.val` 是原 BoundarySphere→RootHandle inclusion。d=0 时左边为整 BoundarySphere、右边为整 coface，**不相等**。后续 relation reflection 要显式利用 stage 1 的 common region 强迫两个 residual representatives 已在 coface，再补 root-3D 的 stage-0 条件；不能逐层使用一个假的 d=0 trace。

### C. 必须产生实际旧商关系的 exact iff

```lean
∀ (T : LevelTree) (x y : BoundarySphere (rootN T)),
  (ArbitraryTree.actualRegions T).Related x.val y.val ↔
  (ActualResidualQuotient.rootActualRegions T).Related x y
```

它是 DS168 generic quotient descent 的实际几何 producer，不能保留为最终 theorem 的未供假设。

### D. 真正 4D consumer：quotient boundary-image homeomorphism

```lean
∀ T : LevelTree,
  ∃ J : (ActualResidualQuotient.rootActualRegions T).Space ≃ₜ
    ((ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T)),
  ∀ x : BoundarySphere (rootN T),
    (J ((ActualResidualQuotient.rootActualRegions T).quotientMap x)).val =
      (ArbitraryTree.actualRegions T).quotientMap x.val
```

J 是同一个原 4D quotient map 在完整原 boundary 上的 induced closed image；原商与原 region 均不重定义。要求输出所有 boundary points 的 forced formula，故 whole parent attaching solid torus / closed normal rim 都被保留。

随后用已证 `rootQuotientHomeomorph T` 的逆与 J 复合，产生真正消费目前 3D **标准**商比较的终端：

```lean
(rootStdRegions T).Space ≃ₜ
  ((ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T))
```

并要求该**同一个** homeomorphism 保留：
- 每个原 branch 的 standard endPoint → 旧 4D actualRegions.endPoint；
- 每个 `parentOuterN p` 的 standard class → 旧 4D `quotientMap(rootOuter T p)`；
- exterior formula 与已证 rootExteriorHomeomorph 的逆一致。

前两条 compound terminal 也已在 probe 中通过精确类型检查，包括两个原 Branch parent 的定义性对齐。

## DS168：只做通用 quotient descent 的 closedEmbedding helper

按 root 已确定的分工，**DS168 不接 one-cap 几何，也不重做 Regions / end / exterior API**。其独占小模块输入只含：

- 两个旧 setoids `rA : Setoid A`、`rB : Setoid B`；
- 一个真实 continuous map `f : C(A,B)`；
- exact relation reflection
  `∀ a a', rB (f a) (f a') ↔ rA a a'`；
- source compactness 与 target quotient 的 T2（actual application 从旧 Regions 提供）。

输出是由 `Quotient.map f` **强制**的同一个 map：
- quotient representative formula；
- `IsClosedEmbedding`；
- `range induced = Quotient.mk rB '' range f`，或等价 subtype image-homeomorphism。

该 helper 的 relation iff 是合理 generic 参数；Claude 必须用 C 项在原边界 inclusion 上实际证明并供应，不能把它保留在 actual theorem 中。generic proof 只需 quotient-lift continuity、relation reflection 的 injectivity、compact-to-T2 closed embedding 与 range representative argument；不需要 nullity、desired embedding 或任何 Casson 几何输入。

Claude 任务的直接 imports 最多三项足够：
1. `ResidualQuotient`（冻结旧树、coface、actual/root Regions 与 quotient 比较）；
2. `ActualFilledCutBallBoundary`（whole-cell boundary iff 与真实 bidisk boundary invariance）；
3. 新 DS168 helper（待真实交付后）。

signature probe 实际只用了前两项，官方435编译 exit 0，未生成对象或重编 dependencies。冻结对象 bank 的顺序是 residual_quotient、design_complement、depth_design、multichild、其 Mathlib overlay，再接原 full-product environment 的 exact LEAN_PATH。

## 不可越过的后续几何边界

即使 D 项完成，也只能称“旧 4D nested-cap quotient 的 boundary closed image 已识别”。它还没有：

- 把原4D caps 资格化为 Freedman p395 的 smooth standard slices，并处理 physical-boundary deletion / 原 Casson attaching pair；
- 从原实际 T₆ 构造 Theorem5.1 的受控 S–B embedding、同一首四阶段 spine 与实际逐层小球；
- 构造 S(Q)、Cantor径向相干4D boxes、design A/Wh 与 `g:Φ→CH`；
- 证明真实 gaps、gaps⁺、threaded disks、countable-null / collar、ABH、CH/DET 或 Poincaré。

因此该 consumer 是正确的第一段几何连接，不可把其输出改名为已完成 Freedman design。

