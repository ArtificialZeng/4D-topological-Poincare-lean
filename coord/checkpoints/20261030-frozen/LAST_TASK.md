# 最后一项任务：精确结论和验证边界

任务：CX-ORIGINAL-FINITE-SOURCE-FOOT-NORMALIZATION。状态：作者完成并冻结；独立数学审查待做。桌面作者目录：
`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_finite_source_foot_normalization`。

入口模块 `OriginalUnitWholeCutConsumer`，命名空间
`Poincare4D.ActualOriginalFiniteSourceFootNormalization`。四个原始API：
`originalUnitWholeCutFromReadyTarget_holds`、
`originalUnitWholeCutPairTarget_holds`、
`originalUnitWholeCutForgetTarget_holds`、
`originalUnitWholeCutPairForgetTarget_holds`。

精确原始目标在 `actual_original_unit_whole_cut_assembly/source/OriginalUnitWholeCutTarget.lean`。Pair只取原T/hT/w。OriginalUnitWholeCutReady保留同一旧见证；对每个正rmax，实际选择aCut、rCut和同一G-prime的Rc，整range落在原U，且有该同一Rc的UnitWholeCutData。h/B、径向chi、成功Rc/比较/containment均不是额外成功输入。源a先定，法向r后定；不能倒过来取不受控半径。

## 已固定供应链

| 目录 | 固定proof | 最终新源模块 |
|---|---|---:|
| actual_finite_planar_closed_disk_motion | 7fc8df9a1d06eef3d1b4f40f926d4d629c56fed1 | 29 |
| actual_original_source_foot_geometry_assembly | 0732e3252cc23b9069a92f9bc518380f2219a486 | 5 |
| actual_original_unit_whole_cut_assembly | 26700e75560da5075036e57040242d51112343b8 | 3 |
| actual_original_finite_source_foot_normalization | 0900a3e2ef661d5d15ac45e3b1813a9706f9cf21 | 12 |

最终回执：
`actual_original_finite_source_foot_normalization/build/AuditOriginalUnitWholeCut-001.json`；
实际原始consumer回执：`build/OriginalUnitWholeCutConsumer-001.json`。
完整hash/供应边/原始冻结类型与复用provider见VERIFICATION.json。root编译wrapper是官方Lean4.35、有限240秒/8GiB/8M保护，未提高。最终审计运行约114秒，正常退出，没有被watchdog杀死。

非重叠审计ALL284/private21/generated122/std3。旧CommonRadial41子门禁已包含在root84中，不能重复相加。49最终源模块零警告；19个复用legacy模块另列，其中6个有历史linter警告，未假装重新变成零警告。legacy缺失的现代回执字段及未找到历史Git源提交处均如实记录；精确源/回执/对象快照留存。17个PlanarRef引用别名只改import名、数学正文不变；29个前沿对象未改，不造半截DifferentialGeometry包遮蔽原库。

## 收尾与限制

已有健康作者没有被覆盖。有限运动作者和原始装配作者遇到模型capacity后，root核实无live writer再接力；保留源码、失败回执、作者归属和计数。最新独立审查也capacity失败，未返回PASS；这项是冻结后的首要复核，而不是等待它导致继续派单。

未来仅做绑定验证可运行：
`python3 environment/verify_checkpoint.py`。
在固定源scope中运行，当前对象缓存仍存在。若迁移机器，先按RESTORE映射绝对路径/供应provider，不能直接把旧回执当新机器的成功编译。当前没有fresh全库构建或最终原题交付。

