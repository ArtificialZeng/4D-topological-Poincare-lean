# 四维庞加莱问题：已验证的条件辅助引理

**此工程不是课题完整解，没有上传到 Math-Challenge。**

`PuncturedSphere.lean` 证明：如果紧 Hausdorff 空间 `M` 的某个去点空间
`M \ {p}` 已经与 `ℝ⁴` 同胚，则 `M` 与标准 `S⁴` 同胚。
证明通过单点紧化唯一性与欧氏空间单点紧化的球面模型完成。

后续增加了反向证明：在紧 Hausdorff 假设下，球面同胚的存在性与某个
欧氏去点同胚的存在性等价。它保证所选去点路线没有悄悄改变目标；并未
构造原题所需的去点同胚。

`CompactSpace M` 和去点同胚都是显式的额外前提。本文件没有从课题给定的
四维流形结构及 `M ≃ₕ S⁴` 构造这些数据，没有形式化 Freedman 的核心定理，
也没有把这些缺口放进新公理或不透明声明。

版本固定为课题快照所用 Lean 4.32.2 与 Mathlib
`905b95818eb32af7874a58b427f50c1711a5e96c`。
在安装该版本的 Lean/Lake 后，可在本目录复现：

```sh
lake update
lake exe cache get
lake build
```

本次实际验证复用了机器上版本完全匹配的 Mathlib 缓存，在该 Mathlib 工程内
执行 `lake env lean -DautoImplicit=false /绝对路径/partial/PuncturedSphere.lean`。
验证记录见 `../analysis/partial-verification.json` 与对应日志。
本次没有另行下载依赖并运行上面的完整工程安装流程。

该引理的传递公理检查输出仅包含 `propext`、`Classical.choice`、`Quot.sound`。
这仅认证此条件引理，不能认证原课题已经解决或 comparator 已接受。
