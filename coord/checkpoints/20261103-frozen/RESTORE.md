# 恢复边界

当前仓库/所有worktree均原位保留，禁止reset --hard/clean/force-push或覆盖他方WIP。固定检查点tag与CHECKPOINT.json给出冻结提交；最后候选在codex-desk独立提交，不是正式语义验收。需要新的人类明确恢复指令，不能靠旧心跳解冻。

本地备份目录/Users/zeng/Lean4D-checkpoints/20261103-frozen。BACKUP_RECEIPT.json会列出增量Git bundle及其此前bundle依赖、87个worktree的保留refs、tracked二进制patch和非ignored WIP逐字节blob清单；冻结六模块当前对象另复制备份。不是整机镜像，也不声称异机新构建；ignored工具链/依赖缓存/凭据/嵌套外部仓库仍留原位。先在新目录核实备份链，禁止直接覆盖现有工作树。

旧检查点保持逐文件原hash。所有作者归属、源码、失败日志、WIP、任务锁和累计运行计数保留；停止任务不把未证项改为完成。
