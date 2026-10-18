# M0：Newman 吞并的真实维数门（只读独立审计）

日期：2026-10-17。范围：本地 `GUIDANCE-v2.md` 与实际参考 Lean 正文；未改参考、canonical 或 Claude 文件。本报告没有运行新的参考构建或声称四维吞并成立。Root 另行负责官方 M0 probes。

## 结论

1. **“图是拓扑的、无需先给 M 全局光滑/PL 结构”是准确的代码事实。** `BufferedChart` 只有实际 `OpenPartialHomeomorph`；固定映射的仿射性与障碍的 PL 载体在该图内。出处是 [NewmanLocalData:64](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Data/NewmanLocalData.lean:64) 与同文件第 94–104 行。
2. **原名称 `localSkeletalAttachmentAt M 4 2 q` 与 `relativeNewmanAt M 4 2 q` 本身是空真目标，不能作为判决实验的几何成功。** 前者仍把 `p+3≤n` 放在其蕴含前件，后者量化的 `NewmanProblem` 仍含同一不可能字段。
3. **不能只把原 Prop 包成 `LocalAttachmentInput` 而保持消费者一字不改。** 必须至少产生无 codimension 的问题类型和局部附着合同，并迁移依赖这些类型的纯组合组装证明。上层有相当大比例仅传递该字段，可以复用证明思路；现有已编译常量不能直接用于新类型。
4. **local 节点之外确有另外两处实用维数消费，但可见正文不表明它们是新的四维深几何墙：** 球形补集连通性实际只需 `p+2≤n`；Connell 的双骨架维数平衡需换用 `p=r=2`，不能直接把原 `hn:5≤n` 改成 `4≤n` 并保留 `r=n−3`。
5. **真正待替代的 local 几何不仅是某个二维盘的消交结论。** 它必须构造完整紧支撑环境自同胚与相对固定、任意小逼近的整个映射修正。当前有限 Casson 清盘不能直接填这个合同。是否能忠实由 DET 关闭，仍未判定。

## 一、必须先消掉的空真

[NewmanLocalAttachment:10](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Membrane/NewmanLocalAttachment.lean:10) 的原声明在第 15–17 行含：

```lean
∀ (g : C(K.space, M)) (X U : Set M), IsClosed X → IsOpen U →
  p + 3 ≤ n → NewmanConnectivity M U p → ...
```

所以 `(n,p)=(4,2)` 的调用必须先给 `5≤4`；在证明该 Prop 时反过来可以由此前件推出任意结论。

[NewmanProblem:82](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Induction/NewmanProblem.lean:82) 的第 99 行仍是 `codimension : p+3≤n`。同文件第 112–114 行：

```lean
def relativeNewmanAt (n p q : ℕ) : Prop :=
  ∀ ... P : NewmanProblem E M n p q, ∀ ε, 0 < ε → P.conclusion ε
```

因此原 `relative_newman_at M 4 2 q` 即使照原样成功实例化，也只给出空类型上的全称命题。下游 `ProtectedPolyhedron` 第 160 行重新构造该不可能字段时仍会失败。

## 二、局部附着合同到底要求什么

仍以 [NewmanLocalAttachment:10](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Membrane/NewmanLocalAttachment.lean:10) 的完整第 10–29 行为准，去掉不等式后才是有意义的候选：

- 有限源复形 `K`，每个面 `card≤p+2`；固定子复形 `L` 上原映射单射，且满足实际 adapted 图数据。
- 障碍 `X` 是闭集，在每张相关图内被一个有限、维数至多 `p` 的 PL 复形包含。
- 已吞并部分 `C⊆(skeleton K p).space` 与一个真正 `SimplexAttachment C V B`；`V.card≤q+2`，其整个像落在给定 buffered core。
- 原 `X ∪ g''C⊆U`，固定部分实际避障碍，以及 `NewmanConnectivity M U p`。
- 对每个 `ε>0`，输出 `g'` 与 **`G:M≃ₜM`**；`g'` 在整个 `L` 固定，处处距 `g` 小于 `ε`，所需整个新骨架像和 `X` 落入 `G''U`，且 `closure{x|Gx≠x}` 紧。

在 `(4,2)`，源/膜允许 **三维** 面；局部障碍允许二维面。候选四维 oracle 至少要覆盖外层归纳实际使用的 `q=0,1,2`，不能只声明一个 `q=2` 的盘嵌入。

## 三、真正的一般位置维数损失

下面是实际正文消费链：

`NewmanTheorem.localSkeletalAttachmentAt_of_relative`
→ `LocalObstacleAttachmentPreparation.exists_conclusion`
→ `NewmanInnerModel.exists_engulfing`
→ `NewmanInnerModel.exists_cell_step`
→ `FiniteGPFaceModel.exists_exceptional_columns`
→ `exists_exceptional_column_complex_of_generalPosition_subsets`
→ `exists_exceptional_complex_of_generalPosition` / `generalPosition_intersection_eq_of_low_dimension`。

关键定位：

| 文件与实际行 | 消费 |
|---|---|
| [NewmanTheorem:19](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/NewmanTheorem.lean:19) | 局部准备先用 `p+1≤n`；该弱界在 `(4,2)` 成立。第 28 行继续把旧强界传入 inner 消费者。 |
| [NewmanPreparedAttachment:32](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Step/NewmanPreparedAttachment.lean:32) | 把 `hp` 传到真实 inner engulfing。 |
| [NewmanInnerStep:68](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Inner/NewmanInnerStep.lean:68) | 生成例外 columns，非仅复制字段。第 111 行另传给 protected-model/下层问题构造。 |
| [NewmanInnerGeneralPosition:89](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Inner/NewmanInnerGeneralPosition.lean:89) | 用一般位置集合交界。 |
| [ExceptionalSubsets:35](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Simplex/Columns/ExceptionalSubsets.lean:35) | `q≥2` 时要求例外交集的维数至多 `q−2`；第 63 行的 `q≤1` 分支要求无非共享交集。 |
| [ExceptionalIntersection:108](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Simplex/Columns/ExceptionalIntersection.lean:108) | 第 115/124 行由 codimension 推出 `dim≤q−2`，是实际整数估计。第 135–150 行是低维完全不交估计。 |
| [OptimalMap:102](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/PiecewiseLinear/Approximation/OptimalMap.lean:102) | 原生最优界是 `dim(P)+n+2≤s.card+t.card`（第 111 行）。 |

`s.card≤q+2`、`t.card≤p+1` 给 `dim(P)≤q+p+1−n`。旧界 `p+3≤n` 正好给 `dim(P)≤q−2`。在 `(n,p,q)=(4,2,2)` 只能得 `dim(P)≤1`，不能得到所需 `≤0`；column saturation 再加一个方向后不满足原低维例外复形的规格。在 `(4,2,1)`，两个二维单形可以发生非共享的横截点交，原低维分支的“只有共享面”也不再由一般位置成立。

这说明原证明不能靠把强界改成 `p+2≤n` 关闭；它不等于已证明四维替代命题为假。几何替代必须改变交集/膜或构造新的环境推送，而非使用同一最优维数界作算术修补。

## 四、local 之外的维数消费：Connell 与补集连通性

### 4.1 enclosing core 连通性可见地只用弱界

[CellEngulfing:12](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/CellEngulfing.lean:12) 仍声明 `hpn:p+3≤n`。正文唯一两次相关算术调用在第 82、88 行：

- ambient `k≤p` 时，调用 [OpenChartComplement:12](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/GeneralPosition/OpenChartComplement.lean:12)，其真实输入仅 `k+2≤n`。
- inside `k+1≤p` 时，调用 [PuncturedCellConnectivity:65](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/GeneralPosition/PuncturedCellConnectivity.lean:65)，同样仅 `k+2≤n`。

因此该具体证明可以按 `p+2≤n` 重新陈述，`n=4,p=2` 的所需算术成立。本审计未运行这个改述的 kernel 检验。它不能让原下一个消费者中重新构造 `NewmanProblem.codimension` 的代码自动有效。

### 4.2 Connell 的低/高骨架平衡确实另用 `5≤n`

[ConnellFromNewman:40](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/ConnellFromNewman.lean:40) 固定 `r=p=n−3`：

- low skeleton：面基数 `≤r+1=n−2`。
- dual high skeleton：[DualSkeleton:94](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/SimplicialComplex/Weights/DualSkeleton.lean:94) 给 `card≤n−r=3`。
- 第 48–51 行要求 high 也满足 `card≤p+1=n−2`，故真实需要 `3≤n−2`，即 `5≤n`。

**不能**仅把 `hn` 放宽而保留该骨架选法。候选四维改述取 `p=r=2`：low 面基数 `≤3`，dual 面基数 `≤4−2=2≤3`；这两个吞并目标都在二维骨架容许范围。对应 enclosing-core 连通性也只需上一节的 `2+2≤4`。这是可执行的外围接口修改，不是已证明的四维 local oracle。

终局 [TwoOpenCells:11](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Sphere/TwoOpenCells.lean:11) 确实只需 `1≤n`；它不是额外四维障碍。已有“吞并一个紧集→两开胞腔”的独立端点也可避开原 Connell 配置。

## 五、最小真实切口与 M0 验收

较小且诚实的替代方案是：

1. 新建不含不可能 codimension 字段的原问题数据类型，保留实际有限复形、相对固定、adapted 图、障碍、覆盖、连通性等数据。
2. 新 `LocalAttachmentInput.attach` 必须是第二区完整合同，**不再输入 `p+3≤n`**。若希望保留可直接检验的弱数值界，可独立明确 `p+1≤n`，不能再暗藏 `5≤4`。
3. 移植外层纯组合组装，而非重做 inner 的高维几何：[NewmanDimensionInduction:38](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Induction/NewmanDimensionInduction.lean:38) 的三次子问题构造在第 55、107、192 行仅复制 `P.codimension`；第 230–245 行的 skeleton-index 归纳本身没有新的环境余维估计。膜、指定图细分与 `singleSimplexNewmanAt_of_localAttachment` 的传输也须使用新问题类型，并且删掉第 52 行对旧字段的传入。
4. protected/quotient 下层重新构造问题的代码仍带该字段，例如 [NewmanQuotientData:174](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/Newman/Protected/NewmanQuotientData.lean:174)、[ProtectedPolyhedron:160](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/ProtectedPolyhedron.lean:160)。绕过完整旧 local 构造时无需把其内部高维 GP 证明当作四维资产；其余消费者也不能继续传旧类型。
5. 再以弱连通性界与 `r=p=2` 或独立 compact-engulfing 端点接上实际全覆盖消费者。

M0 的合格“可复用外层已接通”证据应是对**可实际构造的无 codimension 问题**的条件消费者，唯一新几何输入是完整、非空真的四维 local 合同。原名称在 `4,2` 实例化成功、公理干净或 `relative_newman_at` 成功，都不足以验收。

本次只读结果支持：外层存在明确而有限的可移植切口；不支持：当前整棵树只换一个包装字段即可在 `(4,2)` 原样运行；也未判定 DET 是否真的能提供这一强局部环境附着。文件级全部显式 codimension 命中及原 SHA 保存在同目录 `m0-codimension-locations.json`。
