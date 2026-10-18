OPTIONAL FALLBACK ONLY — DO NOT LAUNCH NOW.
Root has assigned the new DS010 scope to the current Desktop owner at /Users/zeng/Lean4D-worktrees/deepseek, agent/deepseek. The Desktop resumed (observed265→266) and DS009 claim3097ca70 must be preserved. A separate CLI call is forbidden until root explicitly resolves/releases that ownership and leases a new call; this prompt grants no launch permission. Root sync085bc712/integration1040262b applies.

你接手一个新的独立有界证明任务 DS-010-FINITE-POINT-CELL；不是续跑旧Desktop goal，也不是重做DS009/CX009/CX010。你拥有独立数学实现判断权。总预算600秒、25步，仅本次headless调用；不要启动其他agent/model，不更换账户/付费路线/权限，不调整旧256轮目标，也不自动重试。

只有root另行批准fallback且完成租约确认后才使用；当前已有Desktop所有权不能直接启动：
工作树 /Users/zeng/Lean4D-worktrees/deepseek
分支 agent/deepseek
数学唯一写域 research/git_deepseek/DS-010-finite-point-cell/
目标文件 FinitePointCell.lean
先用只读pwd/branch/status核对。若分支不符或有不属于本任务的修改，不重置/清理/强切换；准确报告并停下。不要写codex、claude、integration、其他deepseek目录或旧参考源码/缓存。Git提交是否执行服从本次root最终lease；不推送、不切分支、不改shared registry。若预算不足，保留文件和handoff，由root保存，commit字段保持null。

先读本任务最终契约 coord/tasks/DS-010-FINITE-POINT-CELL.md（若root给的是只读分发副本，则读该精确副本），以及 AGENTS.md / docs/BOUNDED_PROOF_DISPATCH.md；不要dump整个orchestrator state或巨大loader。下面是已经核实的精确目标，不能给它增加desired chart/engulfer假设：

E4 := EuclideanSpace ℝ (Fin 4)。给同一原M的 [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]，原a:M、原S:Finset M，证明
∃u:E4→M, Topology.IsOpenEmbedding u ∧ ((S:Set M)∪{a})⊆Set.range u ∧ IsCompact(closure(Set.range u)).

只需一个或少量紧耦合文件，优先一个FinitePointCell.lean。最终必须有相对紧closure，不要只交“存在包含有限点的open cell”中间引理。不得把任意紧集engulfing、全局PL/smooth结构、给定fitted chart或desired H作为前提。它服务于有限例外原center压入end的后继consumer，不是完整compact engulfing/管族/S2。

已核实可直接复用的imports和API（它们不是需要你重建的库）：
import DS005
import Nonvac
import PunctureRaySeedPrimitive

1. Poincare4D.PunctureRaySeedPrimitive.exists_point_chart (p:M) : ∃j:E4→M, IsOpenEmbedding j ∧ j 0=p。它由原atlas实际产图，不需要预给图。
2. DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact hu hj hB hBU K hK hdim，输入旧全图u、新全图j、原compact B⊆rangeu、finite K且每face.card≤2，输出实际H:M≃ₜM，B逐点fix、原j''K.space⊆H''rangeu、compact movedclosure。这个PUBLIC theorem已消去hnewman/hconn，n4/p1有效。不要退回条件Assembly theorem。
3. DSInteriorGrowth.edgeComplexAt hv、edgeComplexAt_faces_finite hv、edgeComplexAt_card_le_two hv、left_mem_edgeComplexAt_space hv。取v0=0，v1=WithLp.toLp 2 (fun _:Fin4 => (1:ℝ))，用坐标0证不等；K含0，所以新原点x=j0在j''K.space。

实际路线：先Finset归纳。base从a造pointchart；每步保护B=↑已处理s∪{a}（finite所以compact）并调用DS005。定义新图H∘u；用H在B上逐点等于id保留所有原点，用原j0=x与真实engulfing clause加入x。不得把原S换成H''S，也不得把DS007一/两步声明当任意有限归纳。

归纳后取T=↑S∪{a}的有限u原像。Set.Finite.preimage需要InjOn；u开嵌入给injective。有限原像有界，用Bornology.IsBounded.subset_ball_lt取R>0包含它的ball(0,R)。设q=OpenPartialHomeomorph.univBall (0:E4) R，实际source=univ、target=ball(0,R)，用image_source_eq_target得到rangeq=ball，再取最终v=u∘q。u''closedBall(0,R)连续紧、因M metric而closed，包含rangev；closure_minimal后取闭子集便得到compactclosure。不要误用“open embedding自动precompact”。

需要一个实际非空校准：M=E4,a=0,S={2e0}，e0按真实Fin4坐标定义；证明2e0≠0并产同一个u包含0和原2e0且compactclosure。不要只测试empty S。

唯一编译bank（只读）：
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects
其FINAL f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b 已冻结，现已L1 accepted integration0e544e73f135e87b82d25130f48448df817f2b45（terminalfresh5、peerfresh12/all71）；不要扩大该接受范围。该bank记录参考277的单独生产实现disposition，非全库统一strict-safe；你的新target必须strict。禁旧DS006/dev bank fallback、lake update/download和往别人的cache写。需要旧源码时读codex对应 source-snapshots/DS005.lean、source-snapshots/Nonvac.lean，或 primitive目录的PunctureRaySeedPrimitive.lean，只读。

工具：
/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean
用 LEAN_PATH=上面的单bank，--root=你自己的task目录，完整编FinitePointCell.lean，-o/-i只指向task内development/objects。契约有可直接执行的完整命令。不重复编译旧库。失败保留真实log，不把错用旧object当通过。

完成实际proof后，以新空输出prefix做author whole-source compile及全部target-owned原生声明（含private/generated）标准三公理/无unsafe/partial/implemented_by/sorry审计，记录source/tool/object/loader哈希与退出码。预算不足先保存真正Lean主体和确切失败/待审计状态，不能伪报allowned或peer通过。原证明来源和复用credit应明确：DS005/Nonvac为DeepSeek既有证明，pointchart为Codex既有producer，Mathlib为原作者；本次新增的是任意有限归纳+真正球内收缩。自己不得标独立peer/integrated。

有界停止：两次实质路线失败后交精确API/数学障碍，不增desired certificates，不展开一般compact engulfing。预算到就停、保留WIP、不启动第二call。root后续安排独立审查。
