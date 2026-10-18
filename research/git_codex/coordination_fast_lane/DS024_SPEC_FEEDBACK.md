# DS-024：固定提案的五项纠偏与最小单 chart 目标

固定提案：`7c4e64ddb4478291956c4779aefb6940b19efd18:coord/handoffs/DS-024-FORMAL-TO-PARTIAL.md`，2026-10-19 03:20:43 +0800。本次只读、不编译；以下签名是待落实合同，不是新定理或黑箱输入。

## 五项必须修正

1. **阶段编号不是参数空间。** 提案 50–54、81–82 行的 `RegularFamily (Fin n)` 不能跨阶段接 CX108；n=0 时无任何纤维，任意 family/全称式可能空泛成立。固定参数 A，从头到尾不变；目前实际 S2 的 absolute-existence 消费优先取 `A := Unit`。以后若处理 π_k，另固定球面/cube 参数，空间阶段用 j。CX109 的 `exists_uniform_local_regular_of_formal_germ` 已对任意 compact A 在同一空间点给共同邻域；不是缺一个 Fin n 的参数统一版本。其真正不足是不同空间中心的局部实现不自动在重叠上相等。

2. **洞是有限族整盘，不是有限点集。** 59 行 `(holes n).Finite` 只给有限点，不能作为 omitted closed 4-ball 的证明。每个 chart stage 应产 `m : ℕ`、`c : Fin m → OpenPartialHomeomorph E4 P`、`closedBall 0 2 ⊆ (c i).source`、半径2 carriers pairwise disjoint；被避让的是完整 `⋃i,c i '' closedBall 0 1`。一个非退化4球的点集不是 Finite。每 chart 有限，全空间所有阶段合起来须 LF；不能只证明每阶段有限就推出全局 LF。83–84 行也不应要求洞避开其自己的中心——中心本来就在该洞内；需避的是已保护旧域/旧洞或其他指定集合。

3. **穿孔域与晚期覆盖必须写对。** 50–60 行一面 `⋃K_n=univ`、`K_n⊆U_n`，一面声称 U_n 是挖洞域，二者不对应源文。需要覆盖实际最终穿孔开空间，或写 `K_n \ 已产生洞 ⊆ U_n`，并保证最终保留点任意晚期进入域。CX108 还显式要求 chart 外的 domain inclusion 与 whole-parameter 值保持；不是泛称“overlaps compatible”即可。旧域不必全局 nested，不能用任意开集交作为共同 germ。源文 306 页用局部有限 chart 支持保证每点只经历有限次邻域缩小。

4. **formal comparison 是归纳不变量，不能由 CX109 偷出。** 提案28行的固定 p 纤维公式不等于 whole spatial germ 的 d/s 反向恒等，更不保证邻域间拼合。单步输入应保留旧 partial family 以及它的真实 formal homotopy H₂；输出须延长该 comparison，并在一个共同旧邻域保留旧值/旧 comparison。Lashof 305–306 页明确使用 A/B 和“两条 fibration、两条 vertical h.e.”的 comparison lifting lemma。它们若仍缺，应报告精确缺失，而不是加 `uniform_regular_family_across_stages` 这个泛名或把想要的 extension 当证书输入。

5. **文献与 chart 含义纠正。** 提案69–75行的 Freedman design/Casson §§7–9、design links 不是这些洞的来源。直接来源是 Lashof 304–305 页：局部有限坐标覆盖、compact shrunken cores、chart 内有限 PL patch，相对旧域添低index柄；最高index柄中心留小盘。306页是 comparison/稳定共同邻域；307–309页才是射线、管、同时 source omission。这里是原 M/P 的许多实际局部坐标图，不是一个覆盖整个 P 的 puncture-end chart。不要给原 TOP source 添加全局 triangulation/smooth atlas，也不要把该步骤绑到 DET。

可核原文路径：`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`：684–719（印刷304页）、732–747（305页）、749–779（306页）、783–865（307–309页）。L5 已在 `2da3633f2c51a0f797bde3f4c01f82c015f1c149` 实现，勿重复。

## 建议实际分派：一个固定 Unit 参数的单 chart 相对扩张步

不要在这次最小任务结论中再写全局 `∃g:P→E4`，也不要先生产全部无限 exhaustion。先实现印刷305页步骤3–4的一个真实有限 chart stage。旧 partial family 是归纳的实际输入，允许；期望的新 family、所需 whole-collar extension 或 global g 不允许作为输入。

建议 theorem 名 `exists_chart_relative_partial_step`。Lean 形状草案如下，`Formal` 两行只提示现有原生类型；**不是新建待假设的 Prop/structure**：

```lean
-- fixed P with its original T2 / second-countable E4 charted topology
-- A := Unit, unchanged throughout every spatial stage
(f : C(P, E4))
(F : BundleMapRepresentative
  (tangentMicrobundle (E := E4) (M := P))
  (tangentMicrobundle (E := E4) (M := E4)) f)
(N : TopologicalSpace.Opens P)
(g₀ : LashofHandleContract.RegularFamily Unit N E4)
(χ : OpenPartialHomeomorph E4 P)
(C K : Set P) (hC : IsCompact C) (hK : IsCompact K)
(hCχ : C ⊆ χ.target) (hKN : K ⊆ N)
-- actual old comparison, separately supplied, not inferred from point germs:
(b₂ : C(unitInterval × N, E4))
(H₂ : BundleMapRepresentative
  (pullback (tangentMicrobundle (E := E4) (M := N)) ContinuousMap.snd)
  (tangentMicrobundle (E := E4) (M := E4)) b₂)
-- endpoint equations: b₂(0,x)=g₀((),x), b₂(1,x)=f x;
-- H₂ endpoints agree with d(g₀), F|N on actual open section neighborhoods.
```

**应实际产出的有限几何与函数字段：**

```lean
∃ (m : ℕ) (c : Fin m → OpenPartialHomeomorph E4 P)
  (Nplus O : TopologicalSpace.Opens P)
  (gplus : LashofHandleContract.RegularFamily Unit Nplus E4),
  (∀ i, closedBall (0 : E4) 2 ⊆ (c i).source) ∧
  Pairwise (fun i j => Disjoint
    (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)) ∧
  (∀ i, c i '' closedBall (0 : E4) 2 ⊆ χ.target \ K) ∧
  K ⊆ O ∧ O ≤ N ∧ O ≤ Nplus ∧
  (∀ x : O, gplus.eval ((), ⟨x.val, ‹O ≤ Nplus› x.property⟩) =
    g₀.eval ((), ⟨x.val, ‹O ≤ N› x.property⟩)) ∧
  C \ (⋃ i, c i '' closedBall (0 : E4) 1) ⊆ Nplus
```

这段是依赖 proof 字段的签名草案，不是可直接粘贴编译的成品（实际写 Lean 时用命名 existential proof 避免上面的 `‹…›`）。此外必须随同返回：

- `N` 在 `χ.target` 外的 domain inclusion 与值保持，供 CX108 的 hdom/hstep；局部阶段改变只支持在同一个实际 chart carrier。
- 新的真实 base homotopy bplus 与 BundleMapRepresentative Hplus：t=0 是 d(gplus)，t=1 是 F|Nplus；端点在真实共同 section-neighborhood 上比较，不能只说“同伦”。
- 在 O 上保留输入的 b₂/H₂（允许明确共同源缩小），从而下一 chart 可以继续归纳。上述 formal 输入/输出 equations 必须按现有参数限制及 tangent pullback API 展开；此处没有假称它们已经被 CX109 证明。

若要保护此前已挖的洞，可把本步工作源取为原 P 中相应开子流形；但返回洞图和原 P 图之间的 subtype/whole-image 对应须真实给出。不能静默把不同阶段的源当同一类型。

**该分派的成功标准：** 在实际 chart 内由已有有限 derived-cell/低index lifting 工具生产 gplus 和有限整洞，并带真实 formal comparison；不只是选择点/复述 exhaustion。一个非空校准可取原 Euclidean chart、一个紧4球 core、旧域含其边界邻域、已存在的 identity germ 与 identity 旧图，至少显式检查输入可满足。若缺口恰在 comparison lifting，则交回该精确缺失，不额外假设它或声称全局 S2 完成。
