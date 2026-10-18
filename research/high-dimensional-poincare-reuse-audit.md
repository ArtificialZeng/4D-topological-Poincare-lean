# 原仓库高维 Poincaré 依赖链与四维复用审计

审计对象是本地原仓库提交 `fd2f07fba4c6c102ba626c59153ad98da8f0d442`。本报告是**只读源码与精确前提审计**，没有重新编译或公理审计整个高维端点，不把它说成已通过当前正式版的完整高维构建。19 个重点源码的摘要保存在 `research/high-dimensional-reuse/source-audit.json`；未改原仓库、RC3 或已冻结的 135 个主源码。

结论：原仓库确实有可复用且已被本项目部分调用的通用拓扑工具；但高维端点的 `5 ≤ n` 不是一个只需删除的外层保护条件。其内部实际需要同时吞并两个余维至少三的骨架。四维时该组合要求在数值和几何两处失效，现有代码没有提供代替这一步的余维二圆盘技术。因此，不能把高维端点直接特化成四维，也没有在这条依赖链中找到能立即绕过当前四维核心缺口的无额外假设定理。

## 1. 实际调用链

下列路径均相对于 `differential-geometry/`，行号取上述固定提交。

1. `DifferentialGeometry/Topology/HighDimensional/PoincareHighDim.lean:10–17`：
   `poincare_high_dim_topological (h5 : 5 ≤ n)` 的输入是 Hausdorff 的实际 Eⁿ-charted space，以及实际同伦等价 `M ≃ₕ Sⁿ`。先由局部同调推导紧致性，再调用 uniform relative Newman 结果；Newman 输入由实际 `Engulfing.relative_newman_at` 给出。
2. `HighDimensional/RelativeEngulfing.lean:12–25`：
   `nonempty_homeomorph_sphere_of_uniform_relativeNewman` 仍有 `5 ≤ n`，紧致/T2/Eⁿ-atlas 和实际 `M ≃ₕ Sⁿ`。其额外参数是对任意度量空间 N、任意 q 的 `relativeNewmanAt N n (n-3) q`。这里构造相容度量，把 N 取为实际紧核 C 的补空间，再调用 Connell 证明。
3. `Engulfing/ConnellFromNewman.lean:14–65`：
   `exists_two_cells_cover_three_cores_of_relativeNewman` 从三个紧核 A,B,C、三个实际全 Eⁿ 开嵌入 u,v,w 及核的包含关系，构造两个实际全 Eⁿ 开嵌入覆盖 A∪B∪C。该步骤才是维数限制的关键。它对一个 n 维有限复形 D 选择 `(n-3)`-skeleton 及其重心细分中的对偶复形，分别应用实际 cell engulfing。
4. `Engulfing/ConnellFromNewman.lean:67–80`：
   紧致性与三核合并给两个开胞覆盖整个 M；再调用 `Sphere/TwoOpenCells.lean:11` 的球面判别。最终这个判别本身只要求 `1 ≤ n`，不是这里造成四维障碍的部分。

## 2. `5 ≤ n` 真正进入的地方

`Engulfing/ConnellFromNewman.lean:40–58` 有两组实际维数估计：

- 低骨架每个面有至多 `(n-3)+1 = n-2` 个顶点，故维数至多 n-3。
- `SimplicialComplex/Weights/DualSkeleton.lean:94–112` 的 `vertexRestriction_dual_face_card_le` 给对偶面顶点数 `≤ n-r`。代入 r=n-3 得顶点数 `≤3`，即对偶复形维数至多 2。
- Connell 在第 46–51 行必须把后一个上界也降为 `≤ n-2`。其 `omega` 步骤用的正是 `3 ≤ n-2`，即 `5 ≤ n`。
- 随后第 52–58 行两次调用 `exists_cell_engulfing_retaining_compact`，都用 p=n-3；该引理的几何输入是 `p+3 ≤ n`。

**在 n=4 的实际代入：** r=1；低骨架的边确实可满足余维三；但对偶复形允许三顶点的三角形。现有证明需把 `card ≤3` 加强为 `card ≤2`，做不到。改用 r=2 会让低骨架本身成为二维，随后 `p+3 ≤4` 又失败。

更一般地，低骨架维数 r 与对偶维数 n-r-1 都要满足余维至少三，就要求
`r+3 ≤ n` 与 `(n-r-1)+3 ≤ n`；前者强制 r≤n-3，后者强制 r≥2，合在一起强制 n≥5。这是当前双骨架吞并机制的实际数值限制；不是仅因作者在顶层写了 h5。

## 3. Newman 并不是一个隐含的四维余维二吞并定理

`Engulfing/NewmanTheorem.lean:31–36` 的确对所有 n,p,q 证明 `relative_newman_at`，不能据此误读为消除了维数约束：

- `Newman/Induction/NewmanProblem.lean:82–101` 的实际问题数据含有 `codimension : p+3 ≤ n`，以及适配的分片线性图、固定部分上的单射性、闭障碍、开集、连通性和复杂度分解。
- 同文件 `:112–114` 的 `relativeNewmanAt` 是“对所有满足这些条件的 NewmanProblem 给结论”。因此 `relative_newman_at N 4 2 q` 并不能构造一个缺少 `2+3≤4` 的问题实例；它不是四维二维骨架的吞并许可。
- `Engulfing/ProtectedPolyhedron.lean:94–103` 把 `p+3≤n` 和明确的 `NewmanConnectivity` 列为真实输入，在 `:143–164` 把它们装入实际 NewmanProblem 后才调用 relative Newman。
- `Engulfing/CellEngulfing.lean:95–106` 的 retaining compact 版本同样显式需要 `p+3≤n`、实际 `M≃ₕSⁿ`、全 Eⁿ 开嵌入、有限复形及每面 `card≤p+1`。

这条件也在内部几何使用，而非未被使用的字段：

- `Newman/Inner/NewmanInnerGeneralPosition.lean:29–58,88–91` 把 `p+3≤n` 传入实际一般位置的 exceptional-column 复形构造。
- `Simplex/Columns/ExceptionalIntersection.lean:89–124` 用它把非共享交集控制在仿射维数 `≤q-2`，并构造面顶点数 `≤q-1` 的异常复形。`:135–150` 在 q≤1 的分支进一步排除非共享交集。
- 底层真实一般位置估计在 `PiecewiseLinear/Approximation/OptimalMap.lean:102–138`：异常交集的仿射维数 d 满足 `d+n+2 ≤ card(s)+card(t)`。结合 `card(s)≤q+2`、`card(t)≤p+1` 与 n≥p+3，才得到 d≤q-2。把余维三改成余维二只得到较弱的 d≤q-1，原有归纳不能原封不动继续。

## 4. 可以用于四维的具体子结果

| 原仓库位置 | 精确可复用内容与前提 | 四维用途及尚需提供的输入 |
|---|---|---|
| `Homology/Spheres/HomotopySphereCompactness.lean:9–14` | Hausdorff Eⁿ-charted M、实际 `M≃ₕSⁿ` 推出 CompactSpace M，无 n≥5 | 可直接 n=4；本项目 `stable435/formal/Poincare4D/BasicTopology.lean:32–34` 已实际调用，未重写此同调证明。 |
| `Manifold/EuclideanCellCover.lean:12–30,32–55,81–91` | 实际 Eⁿ-charted 空间上的全 Eⁿ 开嵌入；紧致时有限闭胞/开胞覆盖，无维数下限 | 可直接 n=4；`NearHomeomorphismFibers.lean:24–47` 已调用其全欧氏开嵌入，构造任意小实际闭胞邻域。 |
| `Manifold/GeneralPosition/OpenChartComplement.lean:12–34` | 实际 chart disk、`k+2≤n`、实际 `M≃ₕSⁿ`，给半径半球核补空间中 Sᵏ 映射零伦和实际圆盘延拓 | 可用于 n=4,k≤2 的补空间连通性辅助；不等于把圆盘变成嵌入，也不给任意二维复形的 ambient engulfing。 |
| `Manifold/GeneralPosition/PuncturedCellConnectivity.lean:11–70` | 实际 chart disk，`k+2≤n`，原映射零伦或 B contractible，给删球后的实际延拓/零伦 | 可 n=4；但这些是连续映射/同伦结论，不含四维消双点、平坦嵌入或 Casson-handle 标准性。 |
| `Engulfing/CellEngulfing.lean:95–111` | 满足上节全部条件并有 `p+3≤n` 时 retaining compact 的真正 ambient homeomorphism engulfing | 在四维可用 p≤1，即点/边复形。要吞并一般二维骨架，现有接口不适用。完整该依赖链本轮只读，未重新做正式版端点构建。 |
| `SimplicialComplex/Weights/DualSkeleton.lean:38–46,59–125` | 任意有限维实向量空间中的骨架/重心对偶分解和顶点数上界 | 可直接作为四维组合工具；它本身准确暴露上面的 2D 对偶复形，而不是解决它。 |
| `Engulfing/ConnellCover.lean:204–250,303–323` | 真正有限复形 stretch；需实际图 j、凸复形、开集/紧核/边界控制，以及低/高复形已经落入指定开胞的事实 | 可 n=4；可复用收尾 stretch，不能把尚需证明的二维吞并当成已有输入。 |
| `Engulfing/ConnellCover.lean:382–419` | 紧致 Hausdorff Eⁿ-manifold 的三核合并性质 `hmerge` 推出两个全欧氏开胞覆盖 | 维数无下限，n=4 有效；若把完整 hmerge 作为新假设，只是把核心四维几何移到输入，不能算完成。 |
| `Sphere/TwoOpenCells.lean:11–80` | 紧致度量 X、n≥1、两个实际 Eⁿ 开嵌入并集为 univ，推出实际 `X≃ₜSⁿ` | 真正维数无关的最后一步，n=4 立即有效；核心剩余工作是从目标原始假设构造那个实际覆盖。 |
| `HighDimensional/TwistedSphere.lean:182–208`（证明继续至文件末） | 两个实际闭嵌入 `(m+1)`-disk，覆盖 X，交恰为第一个边界且两边界像相同，推出实际 X≃S^(m+1) | m=3 给四维收尾；利用 Alexander 延拓消去边界扭结。不能预先假设任意目标 M 已经具有这两个完整四维闭胞。 |

这些工具的存在应当主动用于后续四维收尾，尤其是已给出实际二开胞或二闭胞分解之后；但它们的几何输入仍须从原题的四维流形与同伦球面假设证明。

## 5. 高维 smooth 路线也没有现成的四维缩短

`HighDimensional/SmoothPoincare.lean:12–44` 的直接 h-cobordism 路线要求实际光滑结构和 `6≤n`，在第 43 行实际以此调用 `hcobordism_strip`。同文件 `:68–72` 的 n≥5 版本直接转调上述 topological 端点。它们的这里所示结论是**同胚**，不能仅凭名字解释成四维微分同胚分类。`RelativeEngulfing.lean:27–37` 的光滑结构存在性则先获得球面同胚，再搬运结构；拿它来预先给未知四维 M 造所需光滑结构会循环。

建议：保留当前四维真实几何主线，同时在得到最终双胞分解时复用 `TwoOpenCells` 或 `twisted_sphere_homeomorph`，不要重写这些通用收尾。若另攻 Connell 路线，必须明确新目标是四维二维/余维二吞并的替代机制；仅迁移 n≥5 端点、换 n 参数或补一个算术证明均不能完成该目标。该依赖链审计不支持宣称已经找到比 Freedman 四维路线显著更短的完整现成证明。


## 6. 能否只补特定单连通补空间中的 dual-2 吞并，复用尾部？

**从实际依赖接口看，可以缩小到这个几何目标；但它仍是新的四维核心定理，当前仓库未提供。** 不必先建立对所有问题的余维二 relative Newman，更不必重写 Connell 的全部组合及紧致性尾部。

一个精确的候选工作目标是：给定原题范围内的度量 E⁴-manifold M、实际 `M≃ₕS⁴`，两个实际全 E⁴ 开嵌入 v,w，保护紧核 B⊆range(v)，以及 chart preparation 真正生成的有限凸四维复形 D，构造一个实际全 E⁴ 开嵌入 v′，满足

```
IsOpenEmbedding v′
B ⊆ range v′
w '' (vertexRestriction (barycentricSubdivision D)
        (lowCentroids D 1)ᶜ).space ⊆ range v′.
```

这里 B 应取 `ConnellFromNewman.lean:32–34` 返回的第二个实际保护核（其类型/紧致性/包含关系均由 `exists_connell_chart_preparation` 给出），而不是任意未标记的模型数据。D 的面顶点数至多 5，对偶复形面顶点数至多 3。若只在这些 prepared D 上证明所需定理已经足够；无须首先推广到所有嵌入二维复形。

随后可按原证明逐段接回：

1. 对低一维骨架，`CellEngulfing.exists_cell_engulfing_retaining_compact` 取 n=4,p=1；`relative_newman_at` 的实际条件 `1+3≤4` 成立。前提仍包括实际图与 `NewmanConnectivity`，没有把 finite stage 当成单连通 ambient。
2. 对高二维对偶复形，用**新证明得出的**上述 actual v′，替换 `ConnellFromNewman.lean:55–58` 的原高维调用。
3. `ConnellCover.exists_two_open_cells_cover_three_cores_of_skeleta`（:303–323）接收的只是这两套实际 open embeddings、保护核和 skeleton 包含关系，不再要求 n≥5。
4. `ConnellCover.exists_two_open_cells_of_compact_three_core_reduction`（:382–419）用紧致性迭代三核合并。
5. `Sphere.TwoOpenCells.nonempty_homeomorph_sphere_of_two_open_cells`（:11–80）取 n=4 得最终球面同胚。

**补空间条件的边界：** 对原 M 内实际 chart disk 的半径半核 C，`OpenChartComplement.lean:12–25` 可在 k=0,1,2 分别使用 `k+2≤4`，给 C 补空间中相应球面映射的连续零伦；初始欧氏开胞删核的低维零伦也有 `PuncturedCellConnectivity.lean:65–70` 可用。`NewmanConnectivity ... 2` 的 ambient 项要求 S⁰、S¹、S² 全部零伦，因此“单连通”这一个口头条件本身还不等于该结构。

即使这些连通性输入真实成立，现有 `NewmanProblem.codimension : 2+3≤4` 仍无法构造；所需新证明必须完成二维圆盘/膜交点与受保护核的真正 ambient 操作、实际开胞参数化及其连续双逆。仅给连续零伦、或把上述 v′ 存成一个条件字段，都没有完成它。有限线性 plumbing stage 的同伦型为圆而非单连通，`step_nullhomotopic` 只消去上个 stage 的像，不能直接补任意 stage 上的 `NewmanConnectivity`；这也与既有 `research/casson-handle-core-entry.md:248–270` 的接口警告一致。

评估：这是一个值得保留的更窄接入口，能复用原库 Connell 的大量尾部；然而未发现现成 lemma 将这项 dual-2 ambient 操作化约为当前已完成的有限塔、连续填充或普通附着同伦等价。若要据此替换 Freedman 主线，应以**实际证明该 prepared-dual-2 吞并**为验收，不能把它当作已知库事实。这一结论没有新增条件性 oracle 模块。
