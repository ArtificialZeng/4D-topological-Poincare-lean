# M0：Mazur 二维脊对无余维限制吞并的障碍

2026-10-17。这是独立的纸面论证与实际源合同审计，**不是 Lean 反例**。未修改参考、canonical、配置或 GUIDANCE-v2；没有启动新数学模块的编译。

## 结论及精确适用范围

1. 当前 `localSkeletalAttachmentAt M 4 2 q` 与 `relativeNewmanAt M 4 2 q` 都是空前提意义下的命题：前者要求 `5 ≤ 4`，后者量化的 `NewmanProblem` 含同一不可能字段。证明这些原样实例不能解决 M0。
2. 若删去余维限制，声称仅由环境可缩、`U` 为开四胞腔及原来的局部 PL 数据，就能将任意固定的有限二维多面体吞进 `G '' U`，则命题为假。Mazur 流形的一个真实有限二维脊已经给出障碍；下文证明只用**这一个脊**，没有偷用“所有紧集均可吞并”。
3. 这不否定原题去点空间的识别。原题还有实际的标准穿孔坐标端部，且已有 simply-connected-at-infinity 结论；Mazur 例子没有这一性质。因此，一个保留并真正使用这些端部条件的**受限**四维吞并命题，仍待判定，不能用本反例宣称它已被否定。

## 1. 有原始出处的实际对象

取 Mazur 的紧致 PL 四维流形 `W`，令 `Σ = ∂W`，有

\[
W\simeq *,\qquad \pi_1(\Sigma)\ne 1.
\]

而且可取一个有限二维 PL 脊 `K ⊂ int W`：`W` 是 `K` 的正则邻域，`W` PL 塌缩到 `K`。这不是把某个未知“任意四维脊存在定理”当输入。

出处：Mazur, *A note on some contractible 4-manifolds*, Ann. Math. 73 (1961), 221–228, [原论文 DOI](https://doi.org/10.2307/1970288)。原文 DOI 的全文本次未能抓取，不能声称已逐页重读。作者书目保存的[原摘要](https://celebratio.org/Mazur_BC/article/214/)直接列出可缩性及非单连通边界。更具体的实际模型由 Edwards 的原研究手稿 [*Suspensions of homology spheres*, Part I，正文 pp. 12–13，PDF pp. 18–19](https://arxiv.org/pdf/math/0610573)给出：二维 duncehat 脊、一个 0/1/2-handle 分解，以及该脊的 PL thickening；正文 p. 13 的性质 (i) 明确陈述可缩 PL 流形及 polyhedral spine。本次已阅读这些页。

本证明必需的正则邻域事实是

\[
W\setminus K\ \cong\ \Sigma\times[0,1),
\tag{RN}
\]

同胚在 `Σ × {0}` 为原边界标记。此式不是从“形变收缩到 K”推出来的。PL spine 是 PL pseudo-spine 的正则邻域结论，见 Guilbault, *Some compact contractible manifolds containing disjoint spines*, Topology 34 (1995), 99–108，[原论文 §2，p. 100](https://bpb-us-w2.wpmucdn.com/sites.uwm.edu/dist/0/158/files/2021/12/Guilbault-Some-compact-contractible-manifolds-containing-disjoint-spines.pdf)，定义后的陈述及 Lemma 2.3 的证明。该论文这里明确给出乘积补集；无需任何四维 h-cobordism 或 Schoenflies。

令 `M = int W`。于是 `M` 可缩、可度量、二可数，是无边界 PL 四维流形，且 (RN) 限制为

\[
M\setminus K\ \cong\ \Sigma\times(0,1).
\tag{1}
\]

## 2. 单个 K 不能包含在 M 中的任何开 R4 胞腔内

反设 `φ : ℝ⁴ → M` 是开嵌入，且 `K ⊂ range φ`。

**第一步：在这个 cell 内取一颗真实闭球。** `φ⁻¹(K)` 紧，故可取 `R > 0` 使它包含在 `ball 0 R`。令

\[
B=\phi(\overline B_R),\qquad K\subset\operatorname{int}_M B.
\]

`B` 是紧闭四球。其边界是嵌在 `M` 中的双领 `S³`，因为 `φ` 在整个 `ℝ⁴` 上定义，原球面两侧的径向环带都在这张图中。这里没有使用未知的“任意嵌入球面局部平坦”定理。

**第二步：球外部单连通。** 令 `E=M\setminus int_M B`。`M\{φ(0)}` 路连通：连通四维流形删一点仍路连通，可在一点坐标球内将路径绕开该点。对 `B\{φ(0)}` 作径向推出并在球外恒等，得到到 `E` 的收缩，故 `E` 路连通。沿上述双领对 `M=B∪E` 用 van Kampen；开加厚的两块分别同伦等价于 `B,E`，交同伦等价于 `S³`。所以

\[
\pi_1(E)\ \cong\ \pi_1(M)=1.
\tag{2}
\]

这一步只用 `S³` 单连通与双领，不需要外部 `E` 已是球或圆柱。

**第三步：端部截面的非平凡群不可能经 E 因子化。** 由 (RN) 与 `B` 紧且在 `int W` 内，可取 `t>0` 足够小，使原边界侧的整层

\[
\Sigma_t=\Sigma\times\{t\}
\]

避开 `B`。从 (1)，包含 `Σ_t → M\K` 是同伦等价，特别在 `π₁` 上为同构。但因 `K ⊂ int B`，同一包含又因子化为

\[
\Sigma_t\ \longrightarrow\ E\ \longrightarrow\ M\setminus K.
\]

由 (2) 其诱导群同态为零，与 `π₁(Σ_t) ≅ π₁(Σ) ≠ 1` 且该包含诱导同构矛盾。

因此，**这个实际二维 K 不能被任何开四胞腔吞并**。特别对于任意开四胞腔 `U ⊂ M`，不存在任何 `G : M ≃ₜ M` 使 `K ⊂ G '' U`，连“不要求紧支撑”的版本也不可能。

### 为什么没有从 K 错跳到所有紧集

上面的矛盾只涉及 `K`、一颗包住 `K` 的球与一层真实乘积端部，已足够。如果另需“所有紧集”的推论，必须再用 (RN)：每个包含 `K` 的开邻域含 `Σ × (s,1)`；每个紧 `A ⊂ M` 均避开足够短的原边界领口。沿 `(0,1)` 选一个在两端邻域恒等的递增重参数，将 `A\K` 推到 `Σ × (s,1)`，并在 `K` 上恒等延拓。这样才能将任意 `A` 推进该球。此补充不是主证明的假设或捷径。

## 3. 它精确否定哪一个 Newman 加强版本

当前真实定义在

- `Topology/Engulfing/Newman/Induction/NewmanProblem.lean:82–101`；
- `Topology/Engulfing/Newman/Induction/NewmanInduction.lean:18–23,59–65`；
- `Topology/Engulfing/Newman/Data/NewmanLocalData.lean:94–104`。

为避免空实例，把 `NewmanProblem` 的 `codimension : p+3≤n` 字段**删除**，其余字段和 `newmanConclusion` 原样保留；这里仅纸面定义这个候选，不改参考文件。选 `n=4,p=2,q=3`，可填其所有其他字段如下。

| 字段 | Mazur 例的实际选择或理由 |
|---|---|
| `source`, `fixed`, `target` | 同一个 `K` 的有限几何三角剖分；在足够大的有限维实空间实现，映射 `g` 是到 `M` 中真实脊的 PL 嵌入。源空间 `E` 在原合同中可以任意有限维，并不限定为 `ℝ⁴`。 |
| `source_dimension` | 每面顶点数 ≤3，当然 ≤`p+2=4`。 |
| `target_dimension` | 每面顶点数 ≤3=`p+1`。 |
| `fixed_injective` | `g` 整体嵌入，所以在 `fixed=K` 上单射。 |
| `obstacle` | `X=∅`，闭且包含在任何 `U`。 |
| `openSet` | 取 `M` 的任意小坐标开四胞腔 `U`。 |
| `localData` | `M` 是真实 PL 流形且 `g` 是有限 PL 嵌入。取覆盖该紧脊的有限 PL 图，作共同有限细分，使图内 `g` 在每个固定面上仿射；缩小 buffered cores。脊外用避开脊的图，`fixed_affine/injective` 条件空真。每张图的 obstacle 取空复形。**这一标准有限 PL 细分构造本次没有 Lean 实现；绝不声称已有一个可直接加载的 Lean Mazur 实例。** |
| `connectivity` | `NewmanConnectivity M U 2` 只要求 `M` 的 `S⁰,S¹,S²` 映射均零伦，及 `U` 的 `S⁰,S¹` 映射均零伦：分别由 `M` 可缩及 `U ≃ ℝ⁴` 推出。 |
| `decomposition` | `R=⊥,Q=K`。所有未覆盖面顶点数 ≤3=`q`，`R` 中映射入 `U` 的条件空真。正是 `engulfingDecomposition_of_face_card_le` 的形状。 |

对这个候选 problem，`newmanConclusion` 要求 `g'=g` 在 `fixed=K` 上成立，因此整个 `g'=g`，其覆盖结论正是

\[
K\subset G(U).
\]

已由第2节否定。所以，**删去 codimension 后的通用 `relativeNewmanAt M 4 2 3` 为假，即使额外要求 M 可缩**。该结论同时警告：若某个去门槛的 local replacement 被宣传为能无额外条件保持原 `local → singleSimplex → relative` 全递推，则这个宣传链不可能全真。这里尚未指定导致失败的某一组逐单纯形 Lean 参数；没有将原来的空真 `localSkeletalAttachmentAt` 称为“已被形式反例否定”。

## 4. 原题仍有的区别与下一核心判据

`M₀\{p}` 来自紧无边界四维流形的删点图，具有与标准穿孔四球同胚的共尾端部。现有 `RecognitionReduction.lean:43–58` 明确把 `SimplyConnectedAtInfinity` 保留在 recognition 输入里。Mazur `int W` 的稳定端部群为 `π₁∂W≠1`，故它不满足这一项。

因此应当拒绝的只是“可缩 ambient 使所有所需条件自动成立”。若继续吞并路线，下一份非空核心合同必须说明：

1. 端部/补集条件落在哪个实际 ambient：原 puncture、删去 protected core 后的 open manifold，还是 membrane 图中删去 obstacle 的补集；
2. 在递归后的 `G '' U` 及新的 obstacle 中，哪一项真实条件被保持；
3. 如何输出整个 `G : M ≃ₜ M` 和 ambient 紧支撑，而不是仅返回一张改动后的曲面。

“π₁-negligible/good group”在此只是需要核对的候选条件名字，本文没有证明它们足够，也没有把它们装进结构字段冒充解决。尤其环境 `π₁=1` 不等于障碍补集 `π₁=1`：在 `ℝ⁴=ℂ²` 中，`ℂ×{0}` 的补集是 `ℂ×ℂ*`，其 meridian 有绕数1，不能在补集中零伦。这一直接例子已说明环境可缩不能代替补集控制。

最终决策：**原样 M0 目标不可作为验收；通用“可缩即可”修复已有纸面反例；限定原题标准端部并保持完整补集控制的修复仍未证明。**
