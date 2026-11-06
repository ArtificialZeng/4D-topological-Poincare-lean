2026-11-07 最新已验证源码与两周对比见[当前进展报告](docs/PROGRESS-20261107-CURRENT.md)。

最新补充：同一配对的完整带标架联合替换（4份新Lean源码），以及Claude实际type-II盘平坦性依赖修订（更新2份源码）。原定理未完成，全新检出完整构建尚未验证。见[本次清单](checkpoint/20261107-verified-joint-framed-supplement/MANIFEST.json)；[上一批5组/18份清单](checkpoint/20261107-verified-joint-cap-open-room/MANIFEST.json)及全部历史保留。

# Freedman 4D Topological Poincaré — private source checkpoint

这是当前 Lean 研究工程的私有备份，包含 Codex、Claude、DeepSeek 的已提交成果、各工作树未提交源码、历史导出版本、审计和依赖来源。**原始四维拓扑庞加莱定理的完整 Lean 形式化尚未完成。**

本次备份没有把草稿、条件归约或“编译通过”提升为原题完成；各模块状态以自己的证明、编译、公理与数学审查记录为准。

- [本次清单与来源](checkpoint/MANIFEST.json)
- [各工作树差异源码和逐文件校验](checkpoint/worktrees/)
- [恢复说明](checkpoint/RESTORE.md)
- [最新详细进展](docs/PROGRESS_20261020_POST_WHITNEY_AUDIT.md)
- [Whitney / DET 接口审计](research/audit_whitney_20261020/REPORT.md)

根目录保留 integration 工作树的快照。`checkpoint/worktrees/` 保存其他工作树相对 integration 的差异；清单所列的 `checkpoint/...` 分支保留每个工作树的完整原始路径。旧本地分支、原 Git 历史及作者未提交修改均未被覆盖。

备份采用逐文件稳定读取，记录捕获时间和校验值；各作者继续研究，因此它不是跨所有工作树的单一瞬间快照。缓存、工具链及凭据不属于源码备份。参考库源码包含时保留其来源，不计为本项目自产成果。
