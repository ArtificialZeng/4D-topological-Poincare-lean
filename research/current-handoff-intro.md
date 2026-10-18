# 四维拓扑庞加莱形式化：527 主线与 Claude 协作检查点

**完整原题形式化尚未完成，未提交。数学定理本身已由 Freedman 证明。本包保存已核验辅助工程、未集成工作和双方咨询记录。**

先读本文件和 `research/core_casson_target/CORE_ATTEMPT.md`，再读 `CandidateTargets.lean` 及同目录三个核心审计。此前咨询的背景保存在 `CLAUDE_核心问题.md`、`research/claude_guidance/GUIDANCE.md` 和 `research/claude_guidance_review/REPORT.md`。机器状态以 `HANDOFF_MANIFEST.json` 与对应验证文件为准；历史报告保留历史状态，不能据旧数字判断当前工作。

## 最新纠偏与核心状态

已按用户最新要求停止局部坐标分支扩张。现直接面对 Casson handle 相对标准化、零标架几何比较与 Theorem 5.1。`CandidateTargets.lean` 在实际商空间上陈述了候选完整 pair 目标、保留开根附着区域的空间、无叶条件和有限标记消去目标，并证明了 raw 附着在 corrected 参数下带扭转的完整等式。该源在 Lean 4.35.0 直接编译和 17 项声明公理查询通过；其中 **16 项是定义、仅 1 项是诊断定理**。所有核心目标仍未证明，raw 模型的零标架资格也尚未建立。

本轮没有关闭 Casson 标准化、Mitosis、Theorem 5.1 或原题。新的工作目标不能被当成完成率进展。具体尝试、失败的实际输入及下一项几何义务均已写入核心报告。

## 已冻结主线

`stable435/formal/`：527 个本地模块，41 个最小移植的 PoincareLib 模块，Lean 4.35.0，Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。最近统一编译 5330 jobs 通过，8834 项传递公理查询通过，只含 `propext`、`Classical.choice`、`Quot.sound`。607 项源码/配置核验记录与本包逐项匹配。

相比之前交付的 511 模块 ZIP，新增了完整环境图拉直、独立 dotted complement 的切开四球与全部折回纤维、径向体的完整标记圆柱坐标、方形三边拉直以及长圆柱的环境球面图。它们没有闭合最终的四维识别，模块数不是完成度。

## 研究区与咨询状态

- `research/slice_fold_comparison/`：通用商空间比较，作者完整源码与全部 11 项公理查询通过，尚未独立复核/集成。其输入含实际同胚及完整足部对应；构造这些输入仍是后续义务。
- `research/triangular_body_ball/`：两源、37 项公开声明，目前两源直接编译通过，尚无完整作者公理门禁或独立复核。中心已校正为 `(-1/3, 3/2, 0, 0)`。
- `research/standard_cut_triangular_coordinates/`：未通过编译的候选，最新日志留下三处 elaboration 错误；不属于通过的主工程。
- `research/standard_slice_normalization/`（若有文件）：组合上述几何坐标的草稿，不宣称通过。
- `research/claude_guidance/`：Claude 的原始交付，原件保留。`CriticalPath.lean` 含 3 个有意 `sorry`，仅作问题登记；独立重编译及公理查询确认其原题外链依赖 `sorryAx`，**绝不导入主工程**。
- 本次协作中新产生的无占位符条件归约、预紧胞腔细化和直接吞并消费者，见 `HANDOFF_MANIFEST.json` 的 `supplemental_checked_sources` 与对应报告。这些是明确带前提的辅助结果，尚未替原题证明缺失的识别/吞并前提。

## 给 Claude 的最难问题

**如何证明任意真正零标架 Casson handle 连同完整附着区域一起标准化，并把这一结果用于原去点四流形？眼前关键是 Theorem 5.1 所需的实际相对重新嵌入，及当前商模型的零标架几何认证。**

已经证明的可缩、无穷远单连通、紧集外存在单连通补集，都不能直接给出这个同胚。最难处仍是四维几何实现与相对 Casson/圆盘嵌入这一层；当前局部图、领口和模型同胚尚未填上它。需要明确输入、输出与消费位置，并将几何存在性本身证明出来。不能把它藏进结构字段、新公理或原题额外假设。

Claude 关于依赖图和用途登记的建议已采纳。其“只吞并紧集必然无法产生嵌套”的判断需要修正：可以每步选择闭包紧的较小开胞腔。对本题紧致原空间，还可考察已存在的双开胞腔球面识别，避免把 Brown 单调并误列为每条路线都必需。详见双方复核文件。

## 验证与移交

包内包含主工程源码、实际用到的 733 个 qinz 参考模块及兼容修补、41 个 PoincareLib 来源/许可、固定依赖清单、保存的构建/公理日志、研究源码和审查记录。未打入 Git 数据、账户配置、工具链二进制、Mathlib 下载或编译缓存。历史超大哈希清单的省略项列于 manifest。

```sh
python3 tools/verify_bundle.py
elan toolchain install leanprover/lean4:v4.35.0
cd stable435/formal
lake exe cache get
cd ../..
python3 tools/verify_bundle.py --build
```

默认检查全部载荷哈希和保存的主线状态；`--build` 在接收机器重编译主线及 8834 项查询。研究脚本中的原机器路径需要适配，不会自动把草稿或含 `sorry` 咨询文件纳入构建。本包已检查逐文件哈希与 ZIP 完整性，未声称它已在另一机器完整重编译。

原题签名与验收要求仍以 `problem.md` 为准。
