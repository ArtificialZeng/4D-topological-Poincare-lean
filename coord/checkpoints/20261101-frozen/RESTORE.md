# 冻结恢复说明

当前不得自动恢复证明。原机所有工作树、历史、缓存和WIP原位保留；本目录是新检查点，不覆盖20261030/20261031旧检查点。

正式ref为`checkpoint/freedman4d-frozen-20261101`。先核对FINALIZATION/BACKUP_RECEIPT中的最终SHA。备份位于`/Users/zeng/Lean4D-checkpoints/20261101-frozen`，含Git增量bundle、87工作树HEAD/二进制补丁及非忽略WIP内容寻址清单。

该增量bundle仍需20261030-frozen的完整baseline bundle，所需commit为b252bcb4a71c11bbf1280f142f4a82fba49833ab。异机先恢复baseline，再在空隔离仓库验证并导入本次增量；不要对现有dirty工作树reset/clean或盲目apply重复补丁。

收据补充行政提交会另存receipt-admin.patch，避免自引用SHA。WIP文件按worktree_id/path/hash/权限或符号链接恢复；补丁和文件副本可能重叠，先核对再应用。

工具链、忽略缓存、凭据与部分外部嵌套库未全部复制；这不是整机镜像，也没有fresh异机全库构建通过的声明。Lean4.35、Mathlib/DG与SmoothInverse显式别名按scope environment和源绑定回执恢复，不替换同名模块。全部未打包项目仍留原位置，不进行清理。
