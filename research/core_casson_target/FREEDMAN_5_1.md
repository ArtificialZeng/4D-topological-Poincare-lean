# Freedman 5.1：原文核对、可执行首试及当前失败义务

状态：原文审计完成，2026-10-17。没有证明 Theorem 5.1、Mitosis 或 Casson handle 标准化；没有修改 canonical 527、参考库或原始 PDF。本报告是检查点材料，不是新的已验证 Lean 定理。

同日核心尝试后续：用户取消检查点任务后，`research/core_explicit_cancellation/CoreExplicitCancellation.lean` 已真正构造全单 kink 父块到独立 dotted complement 的 homeomorphism，并保持完整生成管；root 的 `SingleKinkCancellation.lean` 已据此给出填充后到 B4 的实际同胚。下文“失败”的**完整外标记球对**仍未构造；不应再把它理解为未标记的 B4 同胚也未获得。`OuterCutBands.lean` 另已证明原外侧两带在同一显式 cut-ball 中的全参数位置，仍未证明它们在取消后是无结零标架。

## 1. 先执行哪个真实证明尝试

建议先在**一个真实单 kink 父块、一个零 kink 子块**上尝试 `CandidateTargets.lean` 的 `CandidateFiniteCancellation`，再推广任意有限 kink。输入是现有商 `FiniteKinkActualChildren.Next sign (fun _ => 0) ...`，不是定义成球的新模型。要求实际输出：

1. `FilledParent sign ≃ₜ StandardCompactHandle n` 的双向连续映射；
2. 对每个完整外侧环面参数 `a`，该映射把父侧 `correctedMark sign a` 送到标准 `a`，包括整个闭法向盘及其边缘。

这是 p.394 脚注 8 的零标架检验的一个精确、可证伪模型目标；**尚不能说当前 correctedMark 已通过这个检验**。它也不是完整 5.1 的替代品。

可执行的构造顺序是：现有实际 cut-ball/fold 识别 → 独立标准 dotted-complement 的 cut-ball 标记识别 → 沿完整足部参数下降 → 填入标准子把手 → 追踪整个外侧标记。当前 `standard_slice_normalization` 候选停在中间实际球坐标/足部/整管比较，尚未编译、未冻结；故不能作为完成的证明项。Root 的 `CORE_ATTEMPT.md` 已独立检查 qinz Morse 消去接口：其实际输入还需要光滑 Morse strip、相邻临界指数、唯一穿越轨道及导数条件，现有 C⁰ 商图册没有导出这些输入。同名消去定理不能直接完成这一步。

**本次尝试的精确失败输出**是上述 homeomorphism 与全参数等式均未构造出来。不是缺一个 `simp`，也不是缺新的“消去证书”字段。若改走 Morse 路线，必须先在本实际父块上给出这些几何输入，并从消去输出重新导出同一个完整标记球对。

另有一个已经证明、会影响这次尝试的全参数诊断：

`raw_attachment_on_corrected_mark` 给出

`childInclusion (correctedMark a) = parentInclusion (attachMap (markingTwist a))`。

因此，如果后续几何校准证明 correctedMark 才是所需零标架，原 raw 粘合并不自动成为 `correctedMark a ~ attachMap a`；保留 raw childMark 时父侧要补相反参数修正。此处尚未宣布哪一个是 Kirby 零标架，亦未宣布模型错误；只是中心圈等式不足以消除这个真实全参数义务。

## 2. 5.1 的原文完整输出

已读取本地 `research/sources/freedman1982.txt`，并目视核对原 PDF 印刷页 361、385、391–393、397；相关页面图在 `evidence/freedman_pages/`。另读了印刷页 394–396 的文字与有限 handle-cancellation 论证。以印刷页码为准，OCR 中上下标及开盘点号有损坏。

印刷 p.393 的 Theorem 5.1 从任意六阶塔对 `(T₆, ∂⁻T₆)` 出发，输出某个 **Shapiro–Bing 紧化把手 K 的实际嵌入**，并同时要求：

- 整个附着区域相等 `∂⁻K = ∂⁻T₆`；
- `Fr(K) ∩ ∂T₆ = ∂⁻T₆`，不允许其他前沿碰到旧边界；
- Casson-handle 部分上的嵌入光滑；原文还要求除 `Fr⁺K` 的非流形点外光滑；
- **前四阶脊相等**，不是仅同伦等价或前三阶相等；
- K 确实是 p.394–395 以 ramified Whitehead 定义序列及端部组成分解所定义的 S–B handle，而非任意给定空间的闭包。

所以“新塔抽象嵌入旧塔且诱导 π₁ 零映射”远弱于完整 5.1。现有无限塔的单连通性、紧映射有限分解、stage step 杀 π₁，都没有提供上述相对嵌入或紧化识别。

## 3. 六到十三、六到十二，以及前三/前四的核对

**PDF 的文字确实不同，不能用 OCR 原因抹平：**

- p.392 Theorem 4.5：`T₁₃* ⊂ T₆⁰`，打印的 agreement 为 `C₁₋₃* = C₁₋₃⁰`；补空间映射 `π₁(T₆⁰ \ T₁₃*) → π₁(T₆⁰ \ C₁⁰)` 是同构。
- p.393 Theorem 5.1：打印的 agreement 为 `C̃₁₋₄ = C₁₋₄`。
- p.396 的 5.1 证明使用内嵌的十二阶 `T₁₂¹`，并要求它到旧六阶的 inclusion 杀 π₁。不能把 4.5 的十三改写成十二；应先保留十三阶的几何构造，再截断取前十二阶，并证明所需 nullity。第十三阶在原文叙述中正用于保证最后一批塔在旧环境中的 π₁ 映射为零。

前四阶 agreement 的可执行补证位置是 **4.4 的实际构造**，不是 4.5 的打印声明：p.391 把 4.3 应用于旧六阶的顶部五阶，即绝对层 2–6；4.3 的相对前三阶 agreement 因而保留绝对层 2–4。接着 3.2 Addendum 在已有 3–6 塔之上增加第七层，保留已有塔。连同未改的第一层，这条构造应可加强为保留绝对层 1–4，再对 4.5 七次移位构造逐步归纳。

这里是**由正文构造作出的加强证明路线**，并非已存在 Lean 定理，也不是仅由 4.4/4.5 打印结论作出的逻辑推论。正式实现必须记录被保留的真实脊及 mapping-cylinder 子集，检查 regular-neighborhood/相对边界选择确实不移动它们。若无法给出这项更强保留事实，5.1 的前四阶结论仍未接通。原文 p.392 的“last two conclusions”措辞虽与只列两项不协调，本报告不靠它增补任何新结论。

## 4. 证明依赖中真正的几何内容

| 节点（印刷页） | 实际所需构造 | 当前不能用什么代替 |
|---|---|---|
| Lemma 4.1，387–388 | 删除低阶脊后的 handlebody 计算；完整零标架使消去后成为 unlink；指定双对偶三维子流形测量自由生成元 | 全塔的抽象自由群计算；任意法向绕数归零 |
| Lemma 4.2，388 | 在**指定补空间内**将 distinguished torus 手术成 immersed spherical algebraic dual | 在整个塔中存在某条零伦 |
| 4.1/4.2，385–388 | Casson moves 给新 immersed cores/regular neighborhoods；补空间 π₁ 同构，低阶脊实际固定 | 将新的抽象附着商命名为 reembedding |
| 4.3，388–391 | 互不相交的 immersed annuli、几何对偶球、singular Norman trick；重调零标架；用 3.2 Addendum 把 triangular basis 换回标准塔 | 普通 handle cancellation API 名称；单个 parent 的零伦 |
| 4.4，391–392 | 在旧六阶内、避低阶脊补空间中实际增加第七层 | 外部再附一层产生另一个空间 |
| 4.5，392–393 | 七次相对重新嵌入，保持 whole attaching region；用 transverse disk 与补空间内 nullhomotopy 造几何对偶球，再 piping 到更高 core | `step` 的 π₁ 零映射或任意 embedding |
| 5.1，396–397 | 固定**整个环境边界**的 diffeomorphism，把上部六阶各分量分别放进互不相交且直径趋零的四球；嵌套迭代；最后以端部拓扑延拓到 K | 把 Σfrontier 当连通/可缩；只给抽象极限；任意紧集四维吞并假设 |

p.385 的 3.2 Addendum 明确有两个不同输入：已有塔在环境中 π₁-negligible，以及该塔到环境的 π₁ 映射为零。前者是**补空间控制**，后者是全空间映射；本工程已证后者的实例不能替代前者。

## 5. 若直接攻击 5.1，首个失败条件是什么

从当前实际有限塔直接开始时，最先不能填写的不是末端 End(Q) 连续性，而是下列**内部相对重新嵌入**：在给定旧六阶塔内部构造新的十三阶塔，完整附着区域不变，前四阶脊由加强构造保留，且有原文要求的补空间 π₁ 同构/几何对偶控制。当前代码只会沿新的附着商向前建塔；没有把新塔放回原六阶内部的 map，更没有证明其 image 避开旧脊的相应性质。

可先从 §4 的最小实质子问题攻击：在一个真实零标架三阶模型上完成 Lemma 4.1 的补空间计算，并构造其 linking-circle nullhomotopy，验证它在 `T₃ \ C₁₋₂` 内，而非仅在 T₃ 内。失败判据很明确：若给不出这个补空间内的 nullhomotopy 或完整零标架 unlink 识别，就不能调用 Lemma 4.2/Casson move 建立 4.1。现有完整 marked cancellation 尝试正是校准这个 handlebody 计算的前置几何检验。

即使将上述 Mitosis 全部完成，5.1 还需要一个新的、真正相对环境的可控 engulfing/isotopy 定理：上部六阶具有一维 spine 且相应 inclusion 杀 π₁时，构造旧环境的 diffeomorphism，固定整个边界，把各分量分别压入指定小尺度 disjoint balls。p.396 将此称为“engulfable”，不是一个已由当前 library 实例化的结论。本次没有核实可直接消费的 Lean 定理，不能把它当隐式现成前提。

最后仍要逐阶段给有限截断到 `(H \ Wₙ, ∂⁻H)` 的真实标记微分同胚；由此得到 Y 的一致识别，并利用小直径球的端柱基建立闭包 K 与 K_Q 的连续双射。p.397 的端部论证依赖之前的全几何构造，不能单靠抽象直极限产生。

## 6. 1.1 / Addendum A 与 5.1 的范围

p.361 的 1.1 是**pair** homeomorphism，标准开二把手为 `(D² × int D², ∂D² × int D²)`；第二盘是开盘。Addendum A 进一步给在附着区域 collar 上的 diffeomorphism，并控制其指定盘的像只可能有一个非光滑点。它没有宣称整个 CH 光滑等价于标准把手，也没有直接给出任意指定完整外标记逐点不变。

5.1 不是 1.1 的全部证明。原文 p.361 说明 1.1 的证明在 §6 末组装，届时还以 Theorem 8.1、9.1 为剩余深结果。§5 的 K/Whitehead compactification、§6 design、后续 decomposition/shrinking 步骤不能被“5.1 输出一个嵌入”跳过。本报告没有继续声称完成这些后续依赖。

## 7. 本次可打包与暂停状态

- 本文件及 `evidence/freedman_pages/`：只读原文核验/分析，无新的深定理证明。
- `CandidateTargets.lean`：root 创建并验证的未证目标定义及一个真实附着诊断；本审计没有编辑它，目标定义的编译不算目标证明。
- `research/claude_guidance_review/REPORT.md`：独立短审计已完成；Claude 文件未改。
- `research/compact_engulfing_endpoint/`：两完整源 direct 官方 4.35 exit 0，全部 3 public 的公理检查仅标准三项；源 hash 与 `source-freeze.json` 相符。显式紧集吞并前提尚未证明；没有完整递归 header/config 门禁或独审，未 canonical。
- `research/standard_slice_normalization/`：保留未编译候选与 `DEVELOPMENT.md`，暂停；不得计入已验证结果。
- canonical 527/8834、所有旧冻源与旧 ZIP 不变。本文件写成后停止编辑，不启动新的编译或局部坐标分支。

证据定位：主要原文 txt 约 1195–1270（3.2 Addendum/4.1–4.4 声明）、1291–1517（补空间与重嵌入证明）、1549–1720（5.1/K_Q/证明）；原 PDF 印刷页码优先。重命名、包装及假设目标没有被计为关闭任何核心节点。
