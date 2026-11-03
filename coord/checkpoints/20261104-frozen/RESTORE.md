# 恢复边界

仅在NEW明确人类授权后恢复。在新目录验证备份，不覆盖现有作者worktree。禁止reset --hard、clean、强推或公开push。当前全部源码/WIP/history原位保留。

本地备份目录/Users/zeng/Lean4D-checkpoints/20261104-frozen。BACKUP_RECEIPT.json会记录实际增量Git bundle和前序bundle链、所有worktree保留refs、tracked二进制patch、非ignored WIP内容blob、最后四个scope的正式对象及收据索引。它不是整机镜像；ignored工具链/缓存/凭据/外部嵌套仓库仍留原位，不宣称异机fresh build。先验证bundle链与hash，再在隔离目录恢复。

旧检查点、全部他方WIP、源码归属、任务锁、累计计数和现有权限保持；暂停不等于把未完成数学任务改为完成。后续行政收据单独commit/patch，不伪造自引用freezeSHA。
