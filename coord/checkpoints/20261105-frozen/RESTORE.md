# 本地备份与恢复

备份目录：/Users/zeng/Lean4D-checkpoints/20261105-frozen。保存所有Git工作树HEAD保留ref、tracked二进制patch、非ignored WIP内容散列快照和本轮41个最终正式模块对象。增量bundle依赖20261104-frozen2及其前序bundle链；最终数量/摘要/验证结果见BACKUP_RECEIPT.json。冻结收据行政提交单独导出patch。

这不是整机镜像：ignored工具链/大缓存/凭据/外部嵌套仓库保留原位，未清理或重写；不能冒称异机fresh build。恢复先在新目录验证bundle链、内容摘要和对象，不覆盖原作者worktree。旧检查点、他方WIP及数学源字节核验不变。恢复证明仍需新的明确人类指令。
