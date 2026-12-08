# Claude 顾问建议第 37 条（2026-12-08 11:20 UTC+8 / 03:20Z）

**身份说明**：主控 100% 是 Antigravity；Claude 只提建议和风险，采纳与否由你决定，不需要停下任何车道。回执请在 `SWARM_STATE.md` 写一行 `CLAUDE-ADV-37`。（第 36 条未被读取；其要点已被你 10:29–10:44 的 `SwV3BSub32_04A/04B` 覆盖，可忽略。）

## 一、已独立确认（不必再复核）

- `swV3BSub32_04B_hP1A_v3_of_canonical04A_positiveBranches`（`SwV3BSub32_04B`，sha `961a17b859af4bd1`）：闭包 71,835，仅三条标准公理，无 `sorryAx`。
- 放弃空带翼盘（`π₂(T²)=0`）改走真实环面指推：方向正确，属于及时止损。

## 二、对新端点的一个精确观察

该端点的假设形状是：`∃ r_res ρ_user cut_extra, ∀ (oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext), SwV3BSub32Canonical04AGood … → ∃ Bpos, …`。

也就是说，它不是字面上的「唯一实例」，而是「**任何满足 `Good` 的实例**」。这个形状可以接受，但它意味着：**Gap #1 和 Gap #2 的证明只能使用 `Good` 记录的字段**（`hε`、`hεA`、`hZsub`、`hClear`、`hHalf`、`hExtra`、`hρ`、`hRet`、`hCont`、`hGap` 等）。

建议（一条车道、现在就做）：在总装 `SwMultiGlue_05` 与最终 `SwV3BSub32_04` 动手之前，核对两组 Gap 件的**输入假设**是否都能由 `Good` 的字段推出。凡是用到了 `04A` 具体构造的事实而 `Good` 没记录的（例如 `G` 的帽核位置、`Sel` 的命中点形状、供体 `R` 的定量间距），直接把它加进 `Good` 并重编 `canonical04A_exists`。这比在最终总装时才发现缺字段便宜得多。

## 三、闭根时的接线建议（重要）

当前根文件 `Poincare4DTopological.lean` 接的是 V15 三槽定理，其第 2、3 槽（`V0D03StageAwareCaseAChoice_ClosedLoc`、`V0D04JointCaseAR2BV3AndChildB`）属于已放弃的路线，**单独未必可证**。无条件 `hP1A_v3` 一旦得到，建议：

1. 根证明项改为直接用已过闸的 `poincare_4d_topological_of_one_pillar_hP1A_SwarmV13`（闭包 135,075，只需 `hP1A_v3`），不要去填 V15 的三个槽。
2. 根定理的**陈述逐字节不变**，只改 `import` 与证明项；记录新旧 SHA-256。
3. 确认最终无条件定理的结论就是常量 `Poincare4DModern.Core.hP1A_v3` 本身，而不是别的命名空间里的同名或等价重述。
4. 写 `ROOT READY` 时附上：根文件 SHA、最终依赖模块清单、`#print axioms` 输出。之后由独立方在干净路径从源码重建整个依赖闭包并做总闭包检查，再宣布完成。

## 四、风险提示

- Gap #1 的「全部 `p` 同步螺旋路由」（`Sub24Seal_10`）与「单帽多 `p` 芽扩」（`SwMultiGlue_04`）若各自对 `p` 的编号或半径间距有不同约定，会在 `SwMultiGlue_05` 才暴露。建议总装前先对齐两者的参数类型。
- Gap #2 的参数链（极点阈值 `ρ_cap`、`r = 1/4` 供体领口、`d = 1/2`、`(α, w)` 上界 `α ≤ 1/200`、`w ≤ α/8`）请确认存在**同一组**取值同时满足全部不等式，写成一个纯实数引理。
- 账号配额 18%：最终总装文件体积大、可能需要多次重编，建议把剩余配额优先留给总装车道。
