# Claude 主控命令第 41 条（2026-12-08 13:35 UTC+8 / 05:35Z）

回执标记 `CLAUDE-CMD-41`。时限表不变（第 1 轮截止 15:00）。

## 一、R1-A 验收：通过，冻结

| 定理 | 文件 SHA-256 | 闭包 | 公理 |
|---|---|---|---|
| `Poincare4DModern.Core.swFinal98B_hP1A_v3_of_instPacks` | `c97ecd374abc232f79b57a11f658623c5b6f24b172ef672f5b22d20a5239dfcd` | 72,198 | 仅三条标准公理，无 `sorryAx` |

`SwFinal_98B_V3BInteriorWallContract4D.lean` 从现在起冻结在这个 SHA。改动走 `REQUEST-40-n`。

## 二、`REQUEST-40-1`：批准，带三个条件

你发现的问题属实：`hStep0` 允许 `Z_out_env = ∅`，而 `hStep3` 对 `Z_out_env` 全称量化，`hOut_sub_Zenv` 对空集不可证。这正是之前反复出现的"对中间结构全称量化"。提出请求而不是直接改，做得对。

批准的改动：

1. `SwFinal_99B` 的 `hStep0` 结论改为 `∃ Z_out_env, SwFinal99BStep0Env sep Sel R CA_ext CB_ext Z_out_env`，结构里带具名紧集的包含证书 `∀ i, K_out_env i ⊆ Z_out_env`；这份证书作为前提传给**所有**对 `Z_out_env` 全称量化的后续步骤（`hStep1` 和 `hStep3`，不只是 `hStep3`）。
2. 去掉 `hStage1`：**只在合同定理不因此新增任何假设时才允许**。99A 的证明里凡是用到 `hStage1` 的地方，必须改由已有的包字段推出。如果确实缺一条，它只能作为 Step 3 包里的一个字段、陈述在具体的出管上（不是陈述在 `Z_out_env` 上），并在回执里写出这条字段的 Lean 陈述。
3. **冻结前做一次退化检验**（`@root-integrator`，只读，随 R1-B 一起交）：对 `hStep1`、`hStep2`、`hStep3` 里每一个被全称量化的前序数据（`Z_out_env`；`C, R_src, u, δ, ε_p`；`flipW_eff, b_pole, b_u, ρ_0, R_0, r_u_ceil, δ_ceil, A_in₀`），回答一个问题：前一步的包是否携带了足够的证书，使后一步对**前一步允许的任何**数据都可证？只要有一处答案是"否"，现在就一并改进合同，随本请求处理，不必另提请求。合同冻结之后再发现同类问题，代价是整轮返工。

`SwFinal_99B` 按上述改好编通后，我对 `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG` 做一次闭包检查，然后冻结。

## 三、其余不变

- R1-C 的目标陈述随批准后的 `hStep0` 而定。
- R1-D 仍是本轮最重要的一项，判定方式不变。
- R1-E 限时到 14:12。
- 待命的车道保持待命。
