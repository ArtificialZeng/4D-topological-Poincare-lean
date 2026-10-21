# Actual standard tube 与旧 Whitehead prototype 的有界桥

结论：**PASS（真实一层点公式及完整闭 tube range）；MISSING（四维 carrier / 任意深度共轭 / shrinking 转移）**。

本包直接消费既有 `Poincare4D.BingShrinking.Whitehead.childD`，证明其零实数层输入忘掉实数层后的参数，经过精确 source framing/gauge 和既有 actual target placement，等于现有 `Poincare4D.ActualDepthDesign.stdPattern`。不是把新 `tubeChart` 换名字：`childD_projection` 从原 `childD_apply`、原 `child₀D_mem_localTube`、原 `shiftMap_apply_of_mem` 消去真实 strand shift 的实数层作用。其余 target 放置和 framing 公式复用已证 actual API。

这里当前实际声明名是 `stdPattern`，未创建一个名为 `stdChild` 的替代对象。旧 `DesignTree.place` 和新 actual placement 仍然区分。

## 精确对象与结果

旧对象：`Ambient = Real.Angle × ℝ × ℂ`，`childD (lvlC b)` 是四维 `OpenPartialHomeomorph Ambient Ambient`。新参数：`Parameters = Real.Angle × closedBall (0 : ℂ) 2`。令

```lean
prototypeInput a = (a.1, (0, (a.2 : ℂ)))
prototypePoint s b a = signMap s (childD (lvlC b) (prototypeInput a))
prototypeParameter s b a =
  ((prototypePoint s b a).1, ⟨(prototypePoint s b a).2.2, ...⟩)
inputTwist a = (a.1, ⟨(a.1.toCircle : ℂ)^2 * (a.2 : ℂ), ...⟩)
correctedInput s a = inputTwist (parameterGauge true s a)
```

所有 transverse 参数都是完整 `closedBall 0 2`，包含其边界，不只是 core 或 interior。

新定理 `childD_projection` 的终端类型直接出现原四维声明：

```lean
∀ (b : Bool) (a : Parameters),
  ((childD (lvlC b) (prototypeInput a)).1,
   (childD (lvlC b) (prototypeInput a)).2.2) =
  tubeChart (a.1, (a.2 : ℂ))
```

它进一步给出 `prototypeParameter s b a = signedTubeParam s a`。原 corrected chart 则满足
`signedTubeParam₀ s a = prototypeParameter s b (inputTwist a)`。没有用一个所需 homeomorphism 作为假设。

最终 `stdPattern_childD_point` 同时直接出现原实际 `stdPattern` 和原四维 `childD`：

```lean
∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool) (a : Parameters),
  cofaceParam n (stdPattern sign k a) =
    let q := signMap (xor (sign k) true)
      (childD (lvlC b) (prototypeInput (correctedInput (sign k) a)))
    targetBlock k
      (phaseDiskHomeomorph (innerPhaseExtension sign k)
        (cofaceParam 1 (q.1, ⟨q.2.2, ...⟩)))
```

完整闭 tube 的终端 range 定理为：

```lean
∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool),
  Set.range (fun a => cofaceParam n (stdPattern sign k a)) =
  Set.range (placedPrototype sign k b)
```

`placedPrototype` 正是上述 `targetBlock / innerPhaseExtension / cofaceParam 1` 作用于 `prototypeParameter (xor (sign k) true) b`，未声称它等于旧 `DesignTree.place`。反向 range 见证是
`inverseInput s a = parameterGauge true s (inputUntwist a)`，其中 untwist 的复数坐标为 `a.2 / a.1.toCircle²`。已证 `correctedInput s (inverseInput s a) = a`，这一个右逆充分覆盖完整 range。

符号顺序完整保留：原 sign 的 `xor true`、longitude/normal gauge `(true, sign k)`、source `u²*z` twist、原 `targetBlock`、原 `innerPhaseExtension`。使用已有 `norm_twist` 和 `parameterGauge`；没有另造 phase homeomorphism。`n = 0` 时量化 `k : Fin n` 为空，结论合理地真空成立；此包没有对任何 `d = 0` 或更深的 region 作新断言。

## 为何还不能运输旧 shrinking

1. **维数和失去的实数层。** 旧 `solidTorus 2` 是 `Ambient` 中的四维实数层厚化。`lvlMap` 和 `shiftMap` 都实际进入旧 `childD`。投影忘掉其自由 `ℝ` 层：两个不同的 `b : Bool` 得到相同三维 tube range，尽管旧 `childD_disjoint` 恰靠该层分开它们。所证 projection 不是四维 carrier 的 injective identification。
2. **旧放置与新放置。** 旧 `DesignTree.place` 是 `signMap` 后的 affine `subTorus (vPos r j) (ρPos r)`；新 actual placement 含原四维 handle 的 `targetBlock` 和 `innerPhaseExtension`。本包显式使用新放置于旧 projection，并未证明两种全四维放置相等或共轭。
3. **一层 range 不给迭代共轭。** 旧 `χ` 递推迭代 `childD`、旧 `place`；新 `stdPath` 递推迭代 corrected `stdPattern`。即使一层 raw/corrected range 相等，也不能消去内层 `u²*z` 重参数对下一层 child tube 的作用。仍需证该重参数对所有 descendant tube 的精确作用及 branch/framing 对应。
4. **指定 longitude 的 framing。** 对固定非零 `z`，corrected 的参数是 `(u,u²*z)` 而非 `(u,z)`；只有 `z = 0` 时这项不改变输入。全 tube 的 range 相等不足以运输一个预先指定 longitude 的盘或其 normal framing。
5. **可用旧终端确实有额外几何。** `DesignTree.shrinksInside_rel_stage` 输出的是 `ShrinksInside (D.stage e) (e '' (relPlane ∩ solidTorus 2))`，输入为四维 root chart `e : OpenPartialHomeomorph Ambient X` 及 `solidTorus 2 ⊆ e.source`。其证明使用旧全层 local charts、`Dz` / slice / root plane 控制。现有三维 projection equality 没有供给这些 carrier、相对平面和 all-depth stage 身份。

原 `DesignTree.parent` 只要求 injective，未要求满到全部 `(port,Bool)`；因此可以在纯组合层选择一个 Bool level，而不必错误地把原每条边加倍。但这只是树索引选择，不能补上述实际 charts、placement 或 framing 身份。

有界读取的五个 prototype 模块中，`WhiteheadStages` / `DesignTree` 有真正四维 `ShrinksInside`，`WhiteheadDefining` / `DesignDefining` 有 precise-fibre 假设下的 defining-sequence/shrinkability，`WhiteheadQuotient` 构造该旧模型的商。未发现一个可由上述三维 range 身份直接运输的现成 longitude-disk 或 flat-cell 终端。本包没有把所需 disk、carrier 或 desired map 放成输入后称其已解决。

## 实际后续消费者

新点公式直接供给**一层 actual standard carrier 截面/trace**的计算：当后续实际四维 carrier 的局部参数沿 original zero-level section 落在 `childD` 时，公式消去自由实数层，并把它严格识别为现有 actual standard tube，且保留 sign/gauge/framing。完整 range 公式给该截面闭 tube 的集合等式，无需重证边界 tube 坐标。

下一个真实几何任务是构造并证明实际四维 carrier 的局部 thickening 和原 tree 的 parent compatibility：其全部实数层必须对应原 `lvlMap` 及 strand shift；target placement 必须与现有 actual cap/handle 正常坐标一致；root 相对平面/normal framing 必须匹配；逐层实际 stage 必须由这些已构造 chart 的 image 给出。完成这些**输出证明**后，已有 `DesignTree.shrinksInside_rel_stage` 才是可消费的旧结论。此任务不能被替换成假设已有 all-depth carrier conjugacy 的泛化 transport theorem。

所以本包闭合的是一个真实 local 比较，并未闭合将旧四维 shrinking、flat cell 或指定 longitude 盘用于现有 actual standard regions 的完整桥；不能据此宣称实际 designΦ、gaps+、controlled reembedding、任意 Casson handle、DET 或 infinite ambient limit。

## 直接来源与版本

仅直接读取以下五个旧模块及必要 defs；没有全库扫描或对象哈希普查。以下是源文件最近一次修改的 full SHA，不是重新验证其历史编译的声明。

| 旧源 | 直接 API / 范围 | last-change SHA |
| --- | --- | --- |
| `shrinking/DesignTree.lean` | `childD` :66、`childD_disjoint` :96、`place` :332、`χ` :336、`shrinksInside_rel_stage` :635 | `d07d4d52e33051f2e9c8ab3367c9cb9296d7a1a3` |
| `shrinking/DesignDefining.lean` | `definingSequenceData_stage`、`shrinkableRel_stage` :140 | `8006ff3c875a36f7c6e1592b7db4ee576aec201d` |
| `shrinking/WhiteheadStages.lean` | `stageChart` :197、`shrinksInside_rel_wStage` :301 | `d0fbb9962bf18dd532e96a14bbe1372a377c3b8f` |
| `shrinking/WhiteheadDefining.lean` | old continuum / precise fibres / `shrinkableRel_wStage` | `cd036f856d9da1fd171c92539c990b379f1573ba` |
| `shrinking/WhiteheadQuotient.lean` | old Whitehead quotient | `29d7dd61ab198fb92b4b0d82aa26e80246894f73` |
| `depth_design/DepthDesignContract.lean` | actual `stdPattern` :46、`stdPath` :56 | `5b240dd3d2df4b678e7c6f27c1b06adebed2ce00` |

相关实际 defs：Codex `actual_signed_ramified_design_bridge/ActualSignedCofaceContract.lean` 的 `Parameters` :23、raw `signedTubeParam` :56、`parameterGauge` :71（last change `3a9f383ba0c28fac77ad636efb2151b7edbf122a`）；Claude `shrinking/ActualSignedCoface.lean` 的 `norm_twist` :549、`signedTubeParam₀` :553；`ActualBoundaryPsi.target` :101；`multichild_framed/ActualMultiChildPattern.lean` 的 `patternStd` :190、`cofaceParam_patternStd` :198；`ActualMultiChildContract.multiTarget` :66；`LocalLevelRelUnclasp.shiftMap_apply_of_mem` :167。

## 验证记录与独立语义核查

- 新数学文件 `ActualStandardPrototypeBridge.lean`，直接 imports 为 `DepthTubes`、`DesignTree`。既有对象 bank 只读消费，旧 `DesignTree.olean` 从 Claude `.lake/dev-objects` 解析；未重编任何旧依赖。
- official Lean **4.35.0**：新模块最终 exit **0**，`ActualStandardPrototypeBridge.log` 为空；随后一次 assembled `Audit.lean` exit **0**。精确工具链、搜索路径、命令见 `build.json`。
- gate 遍历新模块全部 **29** 个 owned declarations（含 proof auxiliaries），每项只依赖 `propext` / `Classical.choice` / `Quot.sound`；拒绝 owned axiom、unsafe、partial、implementedBy。三条终端类型和其 axiom 输出见 `Audit.log`。29 是 declaration coverage，不是 29 项独立几何成果。
- 首次新模块 elaboration 的两个局部问题仅为 `Prod.ext` 的 subtype 显式展开和 range 反向见证的 beta reduction；已修复后成功。原失败日志保留 `ActualStandardPrototypeBridge-attempt1.log` / `build-attempt1.json`，未据此重编旧库。
- 独立 subagent 只读语义核查 PASS：原对象同一性、全部 sign/gauge/u²/placement 顺序、完整闭参数、右逆 range 见证、两个 Bool 投影一致、严格一层范围均吻合。其未额外编译、编辑或执行 Git。
- 本 scope 之外数学源码未修改；未执行 Git 修改，提交由 root 负责。
