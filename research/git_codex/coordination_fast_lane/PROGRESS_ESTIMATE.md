# 当前主线进度与信心：低可靠性的主观工程估计

2026-10-19，只读文档估计，未重验 Lean、未改变任何任务/验收状态。
依据是 integration 的 `docs/PROOF_DAG.md`、`docs/PROJECT_STATE.md`，以及
本目录 `DEEPSEEK_UNREACHABLE_CORRECTION.md`。前两份文档含大量历史快照；
局部 OPEN/pending 标签不能覆盖后来已有的精确源码和构建记录。

**核心判断：原题仍未完成。若必须用单一比例表达，现有选定路线的
加权工程进展约35–40%，中点约37%，宽区间25–45%；仍有约60–65%的主观
加权工作未完成。这个量化可靠性低，不能读成“原定理已证明37%”，也不是
剩余时间预测。** 已发表的数学证明当然存在；OPEN 指本工程尚未形式化。

## 权重与实际范围

以下权重仅用于把深几何瓶颈放在正确位置，**合计100%**。每一行的
“进展”是该工作包的主观估计，不按源码、声明、token、提交或门禁次数计数。
尚未集成的作者结果只作为开发进展，不自动升级为正式接受。

| 主线工作包 | 权重 | 主观进展中点〔宽范围〕 | 主要已具备 / 真正剩余 | 可核归属 |
|---|---:|---:|---|---|
| 外层约化、去点到球面的条件终端 | 5% | 100%〔限定范围〕 | 条件消费者及最终去点终端已有；它们所需实际去点同胚不在本行重复计入 | Codex 主线，既有参考成果另保署名 |
| 同一 puncture 的 PHE、literal capped W、两端匹配 | 10% | 100%〔限定范围〕 | 实际拓扑构造已有；兼容 smoothing 与 W 的 product 分别列在下方 | Codex 主线 |
| proper Morse/临界层与全局相对取消/product | 20% | 25%〔15–35〕 | 若干真实局部/有限全层比较已有；原 W 上所有 crossing、2/3 柄取消与无限 proper 装配仍缺 | 已有主要为 Codex；完整 product 未归任何人“完成” |
| 有限 Casson 模型、标记 pair 与几何比较 | 10% | 45%〔30–60〕 | corrected finite pair、无限 corrected quotient、literal H1 零标架及部分真实 cap 几何已有；原论文完整 framed/Whitehead 模型资格与相对比较仍缺 | Codex 的实际几何；Claude 有独立标准模型工具；不是任意 Casson 标准性 |
| actual design、α/β 与 Casson 标准化的 shrinking 应用 | 25% | 20%〔10–30〕 | 通用 sphere/Bing/null/relative shrinking、模型 twists/unclasp 等可用；原 CH 中实际 design、controlled tower/quotient 及真实 α/β 应用尚未供齐 | Claude 的 shrinking/模型工作有实质贡献；Codex 提供部分先决工具/模型；参考论文不计本团队新证明 |
| 原 ambient 几何下的 disk embedding/DET | 15% | 10%〔5–20〕 | 若干局部 move、补空间和有限构造；完整多盘/相对/dual/control producer 尚缺 | Codex/Claude 分属局部和拟装配线；没有完整 DET 交付 |
| 所需 smoothing：S1、C、局部柄、射线/整洞与实际 realization | 10% | 60%〔40–70〕 | tangent/formal seed、实际 C、p0–p3 局部柄、若干共 germ/参数工具与实际整洞推离已有；**原 P 上部分空间实现、相对 formal comparison 及最终 actual local homeomorphism 仍缺** | Codex 主体局部/参数/装配；DeepSeek 的实际径向、管族、共轭、原图与端控制组件不可抹去；L5 合作只计一次 |
| 完整无条件原声明、统一终端构建和最终交付 | 5% | 0%〔0–5〕 | 尚未有消除全部深输入的原定理；完整终端核验/最终语义审查仍须做 | 尚无完成者；集成和审查不另算数学证明 |

按以上中点计算：5+10+5+4.5+5+1.5+6+0=**37%**，剩余63个主观加权单位。
各范围不是独立统计变量，不能据此计算置信区间；权重本身也可能在真实
深证明展开后明显变化。特别是 design/DET/product 三项可能支配远超当前
直觉的时间。因此不能据37%推断“再做1.7倍当前时间就能完成”。

## L5 只计一次，以及最新真实变化

`2da3633f2c51a0f797bde3f4c01f82c015f1c149` 的
`OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff`
已经由作者普通构建 exit0：原 compact metric/charted M、原 p、Contractible P
和 SAME 原洞 carrier 条件实际产生 Ψ；不再供应 Countable、端图、q、H、A 或
有限坏中心作为终端输入。它避免了旧 Chain 对 M/P 的误用，也确实保留整洞。

这项 **L5** 与其 DS012/015/016/018/019/020、中心控制、closed-margin、
whole-hole compression 等组件，只在 smoothing 工作包中算一个连通的进展，
不把“组件成功”“组合成功”“review”“集成”再各算一份。作者普通构建也不
冒称新的独审/all-owned 里程碑。它仍不生产原 P 上所需的局部同胚 g，故不能
把 smoothing/S2 标100%，更不能消去 actual-W product 输入。

旧审计的“not within reach of the current estate”是对当时代码缺口的判断，
不是证明原题数学上不可达；它建议再补 L5 的段落已落后于此源码。另一方面，
其“单独推洞不等于 S2/DET/product”的提醒仍然正确。

## 贡献者与型号：能说什么，不能说什么

- **Codex**：承担主要 formalization/局部参数几何、microbundle/formal 接口、
  finite/infinite corrected Casson 子模型、proper/W 工具、原洞生产者及组合。
  文档记录部分 CLI 使用 `gpt-6.1-sol/max`；不能据此把所有历史源码、所有
  subagent、旧 canonical 成果统一精确归为该型号。
- **Claude**：独立作者线主要是 §§7–9 的 shrinking、相对标准模型及条件装配，
  并有真正的交叉审查。文档记录 routine CLI `Opus5.5/high` 和关键调用
  `Fable5.1`；缺逐提交运行记录时，不把某个历史定理强配给其中一个型号。
  actual design、完整 CH 标准性与 DET 的供给仍不能因模型工具已证而算完成。
- **DeepSeek**：实际 finite engulfing/增长、finite-point cell、径向化、管族、
  共轭、原图运输和端控制有源码与编译成果；其中若干成果直接被 L5 消费。
  不把状态提交、复制参考、条件包装或重选新球再算新的深几何突破。本次未读
  每个运行日志，不能可靠指定全部 Desktop/dsh 历史贡献的具体模型 checkpoint。
- **既有参考作者/库**：Mathlib、微分几何/Newman 等原始证明保留作者信用。
  import-only 移植、参考重编、缓存修复以及审查不等于团队新创数学证明。

**精确“Codex/Claude/DeepSeek各占多少贡献%”不可审计。** Git 作者可绑定源码，
却不能量化数学引导、原证明复用、共同接口、反复修正和独立审查的智力份额；
按行数或提交数分摊反而误导。上表提供有证据的领域归属，不给伪精确饼图。

## 信心与下一关键判断

对已接受的限定局部结论，现有核验支持较高信心；对仅作者新编译的具体
结果，保持候选边界。对整个路线由当前团队补齐并最终独立审计通过的交付，
信心仍偏低，主要风险是尚未展现的深几何 producer，而不是已完成源码的数量。
若沿用先前主观决策口径，可暂记 **约15%，极宽10–25%**；这是低可靠性判断，
不是统计成功概率、模型能力评测或按任何日期的交付保证。未限定时间/资源时，
严格说不存在可校准的“最终成功概率”。

最能改变判断的是：实际产出原 P 上兼容的 perforated-domain realization
并与同一 formal 数据接通；实际原 design/α/β 消去几何输入；实际 W 上完成
相对无限取消/product。更多小模块、更多重复门禁或单个 conditional consumer
不会自动大幅提高整体进度或信心。
