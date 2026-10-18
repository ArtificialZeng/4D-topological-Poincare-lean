# M0 独立合同审计：四维吞并并未由清盘接口接通

2026-10-17。结论来自实际参考源及现有研究端点的完整合同阅读；这是只读逻辑审计，**不是新增 Lean 定理、全库重编或 DET 的独立验证**。21份关键阅读源的 SHA 记录于 `read-source-hashes.json`。当前 whole-compression 几何开发已保存并停止扩展，见 `../core_framed_tube_bridge/WHOLE_COMPRESSION_PROGRESS.md`。

## 1. 最先必须纠正的空真目标

实际路径均在 `stable435/differential-geometry/DifferentialGeometry/` 下：

- `Topology/Engulfing/Newman/Membrane/NewmanLocalAttachment.lean:10–29`：`localSkeletalAttachmentAt` 在第16行显式要求 `p+3≤n`。
- `Topology/Engulfing/Newman/Induction/NewmanProblem.lean:82–101`：`NewmanProblem.codimension` 第99行保留同一要求。
- 同文件第112–114行：`relativeNewmanAt` 量化这些 problem。
- `Topology/Engulfing/NewmanTheorem.lean:31–36` 已对任意 `n p q` 证明 `relative_newman_at`。这不包含四维突破，因为非法维数组合的 problem 为空。

所以原样 `localSkeletalAttachmentAt M 4 2 q` 的结论在引入前提 `5≤4` 后即可推出；`relativeNewmanAt M 4 2 q` 也因无 problem 实例而真。GUIDANCE-v2 建议的

```lean
structure LocalAttachmentInput ... where
  attach : localSkeletalAttachmentAt M n p q
```

若不先改变被包装命题和实际 problem，仍然只包装这份空真命题。它不能向真实四维消费者提供 `NewmanProblem`。此处不新建 Lean 空真“成果”。

## 2. 原始非空合同到底要求什么

将该接口作为未来新四维合同的比较标准时，必须保留下面的输出强度。

输入包括有限源复形 `K`（面维数≤`p+1`）、固定子复形 `L`、连续整源映射 `g`、闭障碍 `X`、开集 `U`、`NewmanConnectivity M U p`、`g` 在 `L` 上单射、适配图覆盖；以及图内一个 elementary simplex attachment `(C,V,B)`。`C` 紧且为子复形空间、维数≤`p`；`V` 面维数≤`q+1`，整面像在 buffered core 内；固定部分在活动面上避开 `X`；`X∪g(C)⊂U`。

输出是两项不同的数据：

\[
g':C(|K|,M),\qquad G:M\cong M,
\]

其中 `g'` 在整个 `L` 上等于 `g`、整源一致地 ε 接近 `g`，并且

\[
X\cup g'\bigl(C\cup(|V|\cap K^{(q)})\bigr)\subset G(U),
\qquad \overline{\{x\in M:Gx\ne x\}}\text{ 紧}.
\]

**没有**输入假设所求 `G`、desired embedding 或 engulfing。**也没有**要求 `g'=G∘g`，所以不能把“正则同伦不延拓”直接当成这整个合同的反例。需要的是另外构造可吞并所需像的环境同胚，并且将它与整源扰动及固定标记相容起来。

`q` 不是 Casson 树高度，而是当前未覆盖骨架的归纳指标。最终吞并二维复形时 `relative` 的参数为 `q=p+1=3`，局部归纳需处理 `q=0,1,2`；在最上一步，活动单纯形可为三维，需吞并其二维骨架。

`NewmanConnectivity` 的完整定义在 `NewmanProblem.lean:13–18`：ambient 的 `S^k` 映射 `k≤p` 全零伦，inside `U` 的 `S^k` 映射 `k+1≤p` 全零伦及 `U` 非空。它没有障碍补集群、端部群或 π₁-negligibility 条件。

## 3. “拓扑图而非全局光滑”正确，但维数门不只是字段搬运

`NewmanLocalData.lean:64–104` 确认 `BufferedChart` 是真正拓扑 OPH；适配性只要求固定面在这些图中仿射，及闭障碍在图像内被有限≤p维复形包住。不需要原流形的全局光滑结构。这部分 GUIDANCE-v2 的判断成立。

但余维门在真实证明里有实质使用：

| 位置 | 使用的真实内容 |
|---|---|
| `Simplex/Columns/ExceptionalIntersection.lean:89–132` | 由 `p+3≤n` 将活动 `(q+1)`-simplex 与≤p维障碍的异常交压到维数≤`q−2`。 |
| 同文件 `:135–152` | 当 `q≤1` 时，除公共面以外完全不相交。 |
| `Newman/Inner/NewmanInnerGeneralPosition.lean:29–60` | 将该交集结论升级为饱和异常 columns，维数需下降，供 lower skeleton 递归。 |
| `Newman/Inner/NewmanInnerStep.lean:80–92` | 真调用 `d.gp.exists_exceptional_columns ... hp ...`，不是只把 `hp` 填回 problem。 |
| `CellEngulfing.lean:12,95` | 其外层 cell 消费者仍接收余维前提；不能由一个旧类型的四维 local 实例消去。 |
| `ConnellFromNewman.lean:13–79` | 还有 `5≤n` 以及低/对偶骨架的维数配平；终局 TwoOpenCells 本身维数无关，并不消掉这些中间义务。 |

一个完全具体的欧氏检查已经解释第一处失败：在 ℝ⁴ 取两个三角形，顶点分别为

\[
(e_1,e_2,-e_1-e_2),\qquad(e_3,e_4,-e_3-e_4).
\]

两三角形的公共点为原点，且原点在两者内部，顶点集合不相交。六点唯一仿射依赖是前三点之和等于后三点之和，全部六个系数非零；因此每个≤5点子集仿射独立，符合四维该一般位置条件。删去 `hp` 后，`q=1,p=2` 的“交仅为共享面”结论会错误地把这个实际交点说成空。`q=2` 时三维活动片与二维障碍在四维通常是一维交，原证明所需的≤0维异常集也失效。

这些是旧一般位置引理的具体障碍，不是未来四维 topological disk theorem 的反例。四维替代必须真正改变几何处理与归纳不变量，不能将不等式换成同名 class 后沿用这些原证明。

## 4. 当前 Casson/Whitney 工作输出与 G 的差别

实际当前端点：

- `research/core_reembedding/FiniteActualDiskClearing.lean:251–261`：返回清除了整盘内部交点的 `g`、相对同伦以及 `RegularStep` 的有限链。
- 同文件 `:65–71` 的 `RegularStep` 是 `ℝ → C(N,ℂ²)`，每时刻为 proper immersion；紧支撑是**源 N 中某个紧集之外映射不变**，不是一个 ambient homeomorphism 的 moved set 紧。
- `ActualEndpointClearing.lean:104–130` 实际从光滑 proper normal immersion、ordinary transverse interior hits、真实边界 exit germ 及唯一纤维等前提构造上述清盘输出。它没有处理任意连续有限三维膜或任意闭多面体障碍的合同。
- `ActualNormalCassonMove.lean:127–130` 真实证明新末态出现两组原来不同像的双点。任意 homeomorphism 后复合保持所有纤维相等关系，所以该改变不可能直接写为整映射 `G∘f`。
- `ConnectedWhitneyMove.lean:253–260` 的整平面结论是源紧支撑 regular homotopy 末态 closed embedding。其前面的 ambient `Φ` 用于搬动**一张局部 sheet，另一张保持**；这不意味着同时对整原曲面后复合同一个 ambient map就能消双点。

因此仍缺以下完整消费链，而不是一个 coercion：

1. 从原拓扑图中任意 membrane/fixed complex/obstacle 构造满足清盘前提的实际光滑局部对象，并控制全部固定源与障碍；
2. 在所需补集中获得真正的、带标记且局部平坦的 clean disk / thickened push 数据，控制其整个纤维与 framing，而非仅 source immersion；
3. 用实际 product neighborhood 或其他合法推送构造 `G`，完成全 `X∪g'(C∪...)` 覆盖、整源 ε 控制、固定 `L`、ambient 紧支撑，并证明这些数据在骨架递归中保持。

DET 给出的一张嵌入盘也不会仅凭“盘存在”自动给出这三个输出。Freedman 原文 `research/sources/freedman1982.txt:162–183` 的 Casson Theorem 3.1 本身还明确使用代数对偶类、偶自交及互交消失等前提；没有“ambient 可缩 ⇒ 任意膜推送”的结论。

本支 compression 开发更不等于 `G`：目前只得到实际原压缩源的 S3 嵌入及若干完整片的识别，尚未识别整个压缩源为 D2；即便识别成功，也仍是一条特定标记曲线的 spanning-disk 消费，而非上述任意 Newman 数据的环境推送。

## 5. 可缩 ambient 不够：已完成严格纸面反证

详见 [MazurObstruction.md](MazurObstruction.md)。它给出真实 compact contractible PL4 `W` 的有限二维 spine `K`，利用正则邻域的**完整乘积补集**证明 `K` 不能包含在 `int W` 的任何开四胞腔中。取 `X=∅, fixed=source=target=K, U` 为一小开胞腔，`p=2,q=3`，去掉 codimension 后 `NewmanProblem` 的其他数学条件全部可满足；固定性强迫 `g'=g`，结论将给出不可能的 `K⊂G(U)`。

这是否定一个精确的**一般候选合同**。本次没有构造 Mazur 的 Lean 对象，没有给出某一步局部 attachment 的逐参数 Lean 反例，也没有反驳额外带原题端部信息的受限合同。

障碍补集还有更直接的基本群区别：`ℂ²` 可缩，而 `ℂ²\(ℂ×{0}) ≃ ℂ×ℂ*` 的 meridian 绕数为1；环境中的零伦并不在补集中成立。故不能把 ambient 单连通直接当作盘嵌入/避障所用补集的单连通，亦不能自动断言 π₁-negligibility。

## 6. 可据此作出的下一步决定

**不应继续证明原样 `localSkeletalAttachmentAt M 4 2 q`，也不应以任意可缩四维 ambient 为通用加强版本。** 前者空真，后者有上面的纸面反例。

若坚持原题吞并路线，先陈述只涉及原题真实 puncture 的非空目标：保留实际标准端部或已证 `SimplyConnectedAtInfinity`，并说明在删 protected compact core、变动 `G(U)` 与有限 obstacle 后所需的补集/相对条件如何产生和保持。不能只将期望 engulfing 或 desired clean disk 装入结构字段。这一受限目标的充分性本次未证明，旧98文件也并非已证明的“零修改四维实例”。

原题的去点空间已有端部与可缩性可以继续使用；上述结果没有否定原题或 Freedman 定理。它只关闭了“ambient 可缩使 M0 自动成立”的捷径。下一项数学工作应是这个明确受限的环境推送命题及其完整 consumer，而非继续增加未接到它的局部几何模块。

### 一手来源与验证边界

- [Mazur 原论文 DOI，1961，pp.221–228](https://doi.org/10.2307/1970288)：本次全文访问失败；可缩且边界非单连通由[原摘要](https://celebratio.org/Mazur_BC/article/214/)核对。
- [Edwards 原研究手稿，Part I，正文pp.12–13](https://arxiv.org/pdf/math/0610573)：实际 Mazur duncehat spine 与0/1/2 handle 模型，本次读具体页。
- [Guilbault 原研究论文，1995，§2 p.100](https://bpb-us-w2.wpmucdn.com/sites.uwm.edu/dist/0/158/files/2021/12/Guilbault-Some-compact-contractible-manifolds-containing-disjoint-spines.pdf)：PL spine 的 product complement。本次读具体定义及证明。
- Freedman 1982 的本地原论文转录 `research/sources/freedman1982.txt:162–183`：Casson criterion 的实际附加前提。

上述纸面推理、源阅读和之前各源已有编译状态严格分开；本批没有新的 kernel/公理 gate。所有 canonical/reference/config 文件保持只读。
