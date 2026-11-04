# 本地备份与恢复边界

备份目录：/Users/zeng/Lean4D-checkpoints/20261104-frozen2。增量Git bundle以前一次20261104-frozen备份及更早bundle链为前提；另存全部工作树HEAD保留ref、tracked二进制patch、非ignored WIP字节及最后两个候选的12个正式模块对象。最终统计与散列见BACKUP_RECEIPT.json。

这不是整机镜像，ignored工具链/缓存/凭据和外部嵌套仓库保留原位，不宣称异机fresh build。必须在新目录先校验bundle链与散列，不能覆盖当前作者工作树。旧检查点和他方WIP原字节核验不变；本次新增检查点不改旧冻结文件。只有新的明确人类恢复指令才能继续证明。
