# S2 下一输入：原文与 actual consumer 的短规格复核

只读规格复核，未写 Lean、未重新证明 S2。已实际查看 `ks1977_page_323.png`（PDF index 323，印刷 p.315）并与本地完整可搜索文本核对。来源是 Kirby–Siebenmann 1977 收录的 Siebenmann Annex C *Topological Manifolds*；原书镜像：<https://www.maths.ed.ac.uk/~v1ranick/papers/ks.pdf>。

## 原文支持的准确范围

- 印刷 pp.313–314，§4：无边界 TOP 流形上的 G-structure 是兼容的局部坐标图结构；切微丛明确为 `M × M`、第一投影、对角 section，与工程对象相符。Thm4.1 的场景是 metrizable、没有紧连通分支的 open 流形，其 differential `G(M) → G⊥(τM)` 为弱同伦等价。
- 印刷 p.315 Thm4.4（本地页 OCR 21–22 行）是
  `π₀ CATᵐ(Mᵐ) ≅ π₀ Lift(τ → BCAT(m))`。
  前一段明确 CAT 可取 DIFF（C∞）、PL 或 TOP。这里是 **unstable rank m**，并非只说明稳定切丛的提升。
- 紧后段（页 OCR 23–28 行）明确四维包含在内，并将首个对 `m=4` 有效的证明归于 **Lashof [50]**。本书同 Annex 的参考表列 [50] 为 *The immersion approach to triangulation*，*Topology of Manifolds* (1970), pp.52–56，并列较长 Aarhus 版本。这里只核对了书中归属及参考表，没有声称已另读 [50] 全文。
- 所用仅是 smooth structure 的**存在性**。此页不足以支持闭四流形的一般光滑化、光滑结构唯一性、任意相对/带指定 germ 的光滑化，或一个给定原 atlas 已经 C∞。
- 本页紧接的 Thm5.1 product-structure theorem 明写 `m≥5`，不能取 `m=4` 填 S2；1969 稳定 PL 分类也不能替代此四维 unstable 结论。Freedman 1982 印刷 p.366 对 connected noncompact n-manifold 的 `BO(n)→BTop(n)` 提升准则与这里使用的存在性方向一致。

## 对照当前 canonical 输入

`ActualMilnorConsumer.lean:36–44` 要求原 puncture `P={p}ᶜ` 上的

```text
ConnectedSpace P → NoncompactSpace P → SecondCountableTopology P →
MetrizableSpace P → (actualPunctureTangent p).IsTrivial →
∃ c : ChartedSpace Euclidean4 P, let : ChartedSpace Euclidean4 P := c;
  IsManifold (𝓘(ℝ, Euclidean4)) ∞ P.
```

该需求在数学范围上是原文支持的 trivial-tangent 特例：原 `ChartedSpace Euclidean4 P` 给无边界四维 TOP 流形；connected + noncompact 排除紧连通分支；metrizable 满足原文使用的可度量条件。第二可数性比此处所需更强。S2 不另需 Morse 函数、good ends、SC at infinity、全局 product 或原流形的 homeomorphism 标准性。

输出允许在**同一原 subtype topology**上另选 smooth atlas；不要求旧 topological atlas 自身所有转换已光滑。这与原文的 DIFF-structure existence 相符。

## 仍需真实补出的桥

1. **germ 到原文输入的表达桥。** 已证 S1 给实际 `GermEquiv τP (trivial Euclidean4 P)`。若沿 Thm4.4，须真正构造 trivial rank-four vector reduction 所对应的 `BCAT(4)`/`BO(4)` lift，并证明它是同一 actual tangent germ 的 reduction；当前代码没有这些 classifying-space/lift 定义和实现。
2. **open smoothing/integrability 本身。** 需证明由上述 reduction 得同一拓扑上的 C∞ 图册。这正是 Thm4.1/4.4 的实质，不能由普通 bundle triviality、S1、对角附近的连续坐标或现有图册兼容性自动推出。

可避免整套 classifying-space 分类的更窄路线：给定实际 tangent germ 的 product partial homeomorphism `h`，其第二坐标 `snd ∘ h` 是 section 邻域上的单一全局横向坐标，实际定义一个与原第一投影横截的 DIFF foliation（转换是 identity）。再只实现 Thm4.1 的 **π₀ 满射/非空性**，将这一 transverse DIFF foliation 实现成 `P` 的 smooth structure，最后翻译为 native `ChartedSpace` 与 `IsManifold∞`。这只是精确下一 proof route，不是已形式化定理，也没有消掉其中困难的 open-manifold h-principle。

因此当前 `noncompact_smoothing` 参数没有发现过强或错误维数要求；S1 已关闭后，S2 仍是上述实际 rank-four smoothing-existence theorem，而非一个纯类型转换。bare proper-product 另是独立剩余输入。

## 本次核对的字节依据

- page image SHA256 `5f20b64707136889595210ae545ac5bcfd0c541dc02e98f6601cc97b38975998`
- page OCR SHA256 `6963f3bb627a9121f41e92819ff0a022080d87fb6adeb9da9bc2159837154aef`
- whole searchable book SHA256 `222ef1d7e0680342fc3b2b7ca886b317e250908613efa2ea0aac4fd55407bb63`
- current canonical actual consumer SHA256 `4fb6a22bfc534abff5f3c0ee1cc5e649825552dfc76935bdb2687b6e30fd727f`

旧 `puncture_smoothing_foundation/SOURCE_CONTRACT.md` 的 S1 未完成叙述是其当时交付范围；本次只读报告承认现 S1 已由 Milnor 批次关闭，不修改旧冻结记录。
