# Lashof 原始证明：有界取证与 S2 最窄消费者

本次只取得、读取和定位原始文献，未写 Lean，未选择全项目路线。

## 1. 已取得的原文

发现入口是 [Powell 的原始文献目录](https://www.maths.gla.ac.uk/~mpowell/topological-manifolds.html)，Immersions 下的三个完整扫描链接。原始文件均实际下载成功，留在 `sources/`；精确 URL、HTTP headers、大小和 SHA256 在 `downloads.json`，所有派生文件及页码映射在 `SOURCE_MANIFEST.json`。

| 原件 | 本次文章范围 | 实际读取范围 |
|---|---|---|
| [Georgia proceedings 扫描](https://www.maths.gla.ac.uk/~mpowell/1969_cantrell%2C%20edwards_topology%20of%20manifolds%20%28Georgia%201969%29.djvu) | 印刷 52–56；完整文件 zero-based 60–64 | 全 5 页 OCR。它是 PL 路线纲要，不是完整的四维开放 DIFF 证明。 |
| [Aarhus 1970 volume II](https://www.maths.gla.ac.uk/~mpowell/aarhus-algebraic%20topology-volume%20ii-ocr.djvu) | 印刷 282–355；zero-based 48–121 | 两部分全 74 页 OCR；关键八页另实际视觉核对。它含完整证明，而非只引 theorem statement。 |
| [AMS 1971 proceedings 扫描](https://www.maths.gla.ac.uk/~mpowell/1971_algebraic%20topology%20%20proceedings-lashof-immersion-approach.djvu) | 印刷 131–164；zero-based 129–162 | 已取得并识别文章与存在性段位置；未把该版本另记为全篇独立精读。 |

Aarhus 文件：SHA256 `5985d428dbff212c78db1fba0422d42d15b282ee610cd9ab1297d9f198c18214`。Georgia：`fdd0c0c3725df8e50916860b41350b5305ae6cc04a0b5f660d668bbb6b857476`。AMS：`d5ed0dcb5f05a9aa174a8e0006d811fcec0df97e26efbf52bc95c3062a6e28a9`。

DjVu 原件不受网页阅读器支持；实际用 DjVuLibre 提取并保留原 OCR 字节，另存 UTF8 文本和文章 PDF。OCR 存在坏字节和公式识别噪声，未冒充无误转写。印刷 293、297、308、309、335、336、337、341 的 PNG 已实际查看，核定核心假设与公式。PDF 页数分别确为 74/5/34；渲染器的 TIFF warnings 如实保留在 `rendering.json`，不影响已查看页面，未伪装零诊断。

## 2. 与 S2 直接相关的原始定理和证明路径

Aarhus **Part I, Chapter 2, p.297** 的 Lees 定理是真正等维 TOP immersion theorem；定义在 pp.291–296。源、靶无边界，源开放；相对集合 X 闭，且为紧集或闭局部平坦子流形，补集各分支的闭包非紧。允许 **X 为空**。其 differential 对 immersion 与 tangent-microbundle-map germs 的半单纯复形给同伦等价。当前只需其 **π₀ 满射**：有形式微丛映射，就有某个实际 local homeomorphism，形式微分与原数据同伦。

没有维数四排除。关键是源开放、没有紧连通分支；不是假设源已有无顶维 handle 分解。一般情况的证明在 pp.304–309：逐坐标片进行欧氏区域的 handle 归纳，暂删顶维 handle 内的小盘，再利用局部有限、互不相交的 proper 射线及其法向管把整个源嵌入剩余区域。p.308 的射线步骤条件是维数至少三，因此涵盖四维。

Aarhus **Part II, Chapter 6, pp.333–341** 随后真正证明：开放无边界流形的实际切微丛若有 smooth reduction，存在诱导等价 reduction 的 smoothing。p.337 是定理，pp.338–341 是全局图册归纳。局部扩张引理 pp.335–336 先在欧氏片去掉有限点后延拓 smoothing；最终得到 M 减局部有限点集的 smoothing，再用 Part I 的嵌入同伦拉回到原 M。

这里的最后映射是 **M 嵌入 M 内一个避点开子集**，不是满射 ambient isotopy，也不声称 M 与整个 M 减点集同胚。因此没有把闭四维光滑填点、四维 Schoenflies 或任意有限二维骨架吞并作为这一步的结论。Chapter 7 的高维唯一性/闭流形结论不是当前存在性消费者所需。

## 3. 与 root 当前 BMR seed 的确切匹配

原文 pp.293–294 的输入是 tangent **microbundle-map germ**；不是全代表总空间同胚，也不是已实现的 immersion。其 underlying base map 可在实现过程中同伦改变。

Root 的 `BundleMapRepresentative τP τR4 f` 已给实际 open source、全 section、投影等式和各 fibre 注入。为与原文的等维微丛映射类型严格对接，可用本批已证明工具实际构造：

1. 沿 `g=id`, `h=f` 的交换方块拉回该代表，得到同底空间 P 上 `pullback τP id → pullback τR4 f` 的代表。
2. 用已证明的 6.4 `toGermEquivOfIdentityBase` 产生实际局部乘积同胚，再与 `pullbackIdentityGermEquiv` 合成。
3. 得到 `GermEquiv τP (pullback τR4 f)`，即保 section/投影的等维形式微丛同构。这不需要补普通 fibre-bundle representation 或全 total-space homeomorphism 假设。

**本次建议供 root 选择的最窄下一 producer**（只给目标形状，未写/未编译定理）：对于原 puncture P，输入它已有的实际形式 BMR，构造

```text
∃ g : C(P, Euclidean4), IsLocalHomeomorph g
```

原 benchmark 已供 P 的 Hausdorff、第二可数、无边界、connected/noncompact 条件。若希望记录 differential 的同伦，可另保留；拉回 smooth atlas 的消费只需上述存在性。不能要求输出 `g=f`：例如 seed 的 f 可以是常值，而 local homeomorphism 必不可能是常值。也不要求 g 全局单射、proper、满射或 P≃R4。

该 producer 一旦实际证明，geometry 已定位的 local-homeomorphism 拉回光滑图册接口可以消费它，给 canonical `noncompact_smoothing` 要求的同一 topology 上 `ChartedSpace` + `IsManifold∞`。现在缺的不是 BMR 数据的任意新字段，而是 Lees 等维开放存在性定理本身。

## 4. 原证明仍需的深输入，不应由 S1 冒认已完成

- Part I Theorem A（pp.295–296）：微丛映射相对限制的参数同伦提升；原证明用 covering-homotopy。S1 已给同伦不变性，不自动等于所有这种带指定初值、相对 germ 的提升。
- Theorem B（pp.296,310–317）：实际 immersion 的相对参数延拓；通过邻近 immersion 的因子分解转成 isotopy extension，再做低于顶维的 handle 归纳。
- Theorem C 和 Chapter 4（pp.312,318–321）：真正紧支撑、多参数 TOP isotopy extension，证明依赖 Edwards–Kirby embedding-space deformation/local contractibility 定理。
- 一般源的全局归纳（pp.304–309）：欧氏片内真实 handle 数据、局部有限覆盖/无限过程控制、互不相交的 proper 射线与法向管、避开局部有限小盘的实际嵌入同伦。

本轮只钉住这些准确来源和输入，不声称上述深工具已在工程中全部可用；未搜索/移植其代码，也未擅自改选整项目路线。无需再为当前 S2 引入闭四维 smoothing 唯一性、全 BO 分类、Morse 函数或 proper-product 结论。
