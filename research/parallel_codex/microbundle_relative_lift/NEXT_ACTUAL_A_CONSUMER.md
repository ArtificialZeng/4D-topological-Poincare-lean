# Theorem A 与 actual puncture consumer：下一真实接口核对

本次只读规格核对；不新增 Lean 分支或 simplicial 库，不改冻结源码。依据为保存的 Lashof/Aarhus 原文 printed pp293–300（`open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`；对应 p295/p296 扫描已复核）、当前 canonical Lean，以及新冻结 `HornRepresentativeExtension.lean`。

## 1. 原文 A 究竟输出什么

- pp293–294：`R_dg(τM,τQ)` 的 simplices 是保参数投影的微丛映射，近指定空间集合与 `1×dg` 相等；不是实际底空间 immersion。
- p295：`R(τM′,τQ)` 使用 **某个 M′ 的开邻域 U** 上的全参数微丛映射，并按更小空间邻域相等来识别；Theorem A 断言 restriction 是 Kan fibration。
- p296 的实际 filling 问题：给 Δ×τU 上的 φ、horn×τM 上的 ψ，二者在 horn×τU 相容，产 Δ×τM 上延拓，且在某个更小 M′ 邻域仍与 φ 相等。原证明采用 deformation + 微丛 covering homotopy。其输出仍是 formal microbundle map。
- p297：真正 immersion theorem 是 differential `d:Imm_g(M,Q)→R_dg(τM,τQ)` 的 homotopy equivalence；原证明还用 A、B 和实际 handle 归纳。p297–300 先证明单个 m-disc，p301 起证明低于顶维的 handle，随后拼接与 open-manifold 总步骤。A 不是这个 realization 定理本身。

## 2. 新真实 producer 与原 p296 数据逐项对应

`HornRepresentativeExtension.lean:441`

```text
exists_horn_representative_extension (k:Fin(n+2)) [NormalSpace M]
  ξ η C U hC hU hCU fH fU Ψ Φ O₀ hO₀ hsO₀ hcompat
```

实际类型对应：

| 原文 | 当前真正 Lean 数据 |
|---|---|
| Δ | `Simplex(n+1)`, literally native `Convexity.StdSimplex ℝ (Fin(n+2))` |
| Λ | actual closed subset `horn k` |
| τM |任意实际 `ξ : Microbundle E M T`，可实例为 actual tangent |
| φ on Δ×τU | `Φ : BundleMapRepresentative (pullback ξ (neighbourhoodProjection _ U)) η fU` |
| ψ on Λ×τM | `Ψ : BundleMapRepresentative (pullback ξ ContinuousMap.snd) η fH` |
| overlap germ equality | actual open `O₀` in the overlap pullback, whole section included, both real source memberships and physical target equality |
| extension | constructed actual BMR `R` on the original full Δ×M pullback, over constructed continuous base map f |
| original horn / smaller neighbourhood agreement | for **every** z in R.source, the original tagged physical point belongs to Ψ.source / Φ.source and has the same value |

This is an all-parameter representative result. It is not merely agreement at the zero section, an initial-face point, or one parameter. In particular no extra unknown all-parameter initial germ remains among the outputs: R.source is genuinely open and contains the **entire** Δ×M section. Its horn restriction and its restriction to Δ×V are actual common domains with the original representatives. Microbundle germ equality is exactly the kind of shrinking this supplies.

Compatibility is not strengthened to an assumed ambient-global domain: line93 `exists_ambient_overlap_germ` constructs the actual ambient O from O₀ by an explicit homeomorphism and induced topology. The closed S₂ representative, continuous base map and common domains are all constructed. Base-map agreement on overlap follows from equality at the section followed by target projection (private `glue_closed_representatives`, line263).

The endpoint leaves M unchanged, so the pullback of the source tangent data does not move spatially. Direct precomposition preserves fibre injection and uses no desired lift. This deliberately avoids an unnecessary source/target transport subproblem in this particular p296 construction. There is no claim that the resulting base map f is an immersion, or that parameter precomposition depending on M preserves genuine-immersion derivatives.

## 3. Actual seed / smoothing consumer 的确切要求

Canonical `OpenImmersion/FormalImmersionSeed.lean:71–77` already proves

```text
nonempty_actual_puncture_formal_immersion h p f :
 Nonempty (BundleMapRepresentative (actualPunctureTangent p)
   (tangentMicrobundle (E:=Euclidean4) (M:=Euclidean4)) f)
```

for **every** actual continuous f:P→Euclidean4, where P is the same puncture. `FormalImmersionPullback.lean:37–45` converts this to a real germ equivalence with the target tangent pullback; Milnor6.4 supplies openness after actual shrinking. It does not make f a local homeomorphism.

The unclosed actual obligation is explicitly present in `OpenImmersionConsumer.lean:24–32`:

```text
ActualPunctureOpenImmersionInput p : Prop :=
  ConnectedSpace P → NoncompactSpace P → SecondCountableTopology P →
  MetrizableSpace P → ∀ f:C(P,Euclidean4),
    Nonempty (GermEquiv (actualPunctureTangent p)
      (pullback tangentEuclidean4 f)) →
    ∃ g:P→Euclidean4, IsLocalHomeomorph g
```

Lines46–49 use only f=constant0, obtain the formal seed, invoke the **still unproved** realization argument `realize`, then use an already-proved local-homeomorphism pullback atlas. Thus this actual consumer needs only the existence / π₀-surjectivity consequence of Lees. It does not need a full simplicial germ complex implementation before it can consume an independently proved existence realization.

**判断：新 A producer 关闭了 p296 的实质代表层延拓，但尚不足以 discharge `realize`。缺口不是再补一个 initial-face germ；是把 formal data 真正实现为底空间 local homeomorphism 的 B/handle/open-manifold 论证。** 即使立即完成所有 simplicial 包装，也不会自行产生这个 g。

## 4. 还有哪些仅为 A 命名/包装的步骤

若主线确实要引用“Kan fibration”的 native statement，还需：

1. 定义 formal-map simplex 的实际 germ 等价（包括空间邻域缩小）及面限制，核对切微丛 pullback total 与“参数×原total”的字面 homeomorphism。
2. 从原来逐 face 的有限相容 germ 数据实际拼成 Ψ on the entire horn；当前终端输入是已给的 whole-horn representative。已有6.6实际有限 closed-cover pasting 是可复用 producer，不是新的 desired-map field；必要时从原有限面数据抽出共同 section domains。
3. 将当前 extension 的 whole-source exact agreement 转成上述 germ quotient 的填角等式。

这些不是物理 immersion 的生成步骤；当前 actual puncture existence consumer 没有要求这些包装类型。除非后续明确选择完整 Lees homotopy-equivalence路线，不建议先扩完整 simplicial 库。

## 5. 供主线程选择的最窄实质下一 producer（尚未实施）

原文 pp299–300 的一步 c 给出可独立核查、真正连接 formal→local immersion 的起步：**固定一点的 formal fibre 可以实际评估成一个局部 immersion，而且紧参数可取共同开邻域**。它供 pp298–300 的 0-handle 起步，而不是直接替代全局 handle 归纳。

针对 actual Euclidean4 target，精确可写为以下非最终目标字段的真实 producer：

```text
A compact parameter space (可直接取 native Simplex n),
P topological Euclidean4 manifold, p:P,
f:C(A×P,Euclidean4),
F:BundleMapRepresentative (pullback tangentP ContinuousMap.snd)
    tangentEuclidean4 f
⊢ ∃ U:Set P, IsOpen U ∧ p∈U ∧ ∃ g:C(A×U,Euclidean4),
    (∀ a, IsOpenEmbedding (fun x:U ↦ g(a,x))) ∧
    ∀ a x:U,
      (⟨((a,p),(p,x.val)),rfl⟩ : PullbackTotal tangentP snd)∈F.source ∧
      F.toFun ⟨((a,p),(p,x.val)),rfl⟩ = (f(a,p),g(a,x))
```

这里 g 是原 F 在固定 source fibre 上的**实际值**，非存在 local immersion 的输入证书。源区由原 F.open_source、whole-section membership 和紧参数 tube lemma 产生；每片单射由 F.fibre_injective 与固定 target first-coordinate 推出；实际 openness 可复用已验 topological invariance-of-domain。g(a,p)=f(a,p) 自动来自 map_section。全参数连续由原 F.continuousOn 与实际 source restriction 得到。

这是目前一个最短的真实“进入 immersion 侧”producer，可服务原文 disc起步；然而将这些局部 g 兼容扩到整 actual puncture，仍需要原文 B/低于顶维 handle 延拓及 open 情形的实际可穷尽拼接。本文不把这个局部目标、A 的代表层结果或 simplex 包装，宣称为已证全局 realization。

## 6. 冻结与门禁

新 extension source SHA `36b096c012a4d0dafc37b504f33bfb4108e425114d6c3cad348b5f40c4daa07b`。作者 fresh2/all109(public21,newpublic8) 标准三公理，6207实际headers含Init，61636 hashes fixed；`horn-representative-evidence/verification.json` pass=true。源码保持静止，独审由主线程/supported安排。本报告只读，不新增 Lean 或更改任何冻结/参考/canonical 文件。
