# 恢复说明：须先取得新的人类明确恢复授权

当前只读，不要reset、clean、覆盖工作树或自动启动作者。

1. 先读README、PROGRESS、LAST_TASK、NEXT_MODEL、CHECKPOINT及EVIDENCE，核对最新人类权限/暂停变更。
2. 原机各worktree/WIP仍在原位置。HEAD、状态、binary补丁、非忽略WIP哈希见本地备份worktrees.json及wip-manifest.json。公共Git仓库refs由bundle保留。integration的5项历史外来tracked WIP、codex-desk的历史watchdog WIP均不得清理或认领。
3. 异机先恢复20261030-frozen/freedman4d-all-refs.bundle，再验证并fetch本次incremental bundle；本次需要旧baseline commit作为prerequisite。按清单独立重建各worktree，不把dirty目录覆盖已有作者。
4. WIP是内容寻址副本与binary补丁。在空隔离目录校验后按worktree_id/path恢复权限/符号链接；补丁与文件副本有重叠，先核对index/worktree状态，不盲目重复apply。脚本未reset、clean或stage作者WIP。
5. 忽略缓存、工具链、凭据和外部嵌套库未全部打包，仍留原位置。这不是整机镜像，未声称异机fresh全库构建通过。环境绝对路径、Lean4.35、Mathlib/DG pin、aliases见scope environment/receipt，恢复时显式处理。
6. 新证明先核实互斥、实际PID、唯一scope与精确consumer，随后可从未证根raw接续。历史READY不是授权，不要启动旧supervisor/GUI作者。原题尚未完成。
