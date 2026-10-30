# 安全恢复本冻结检查点

默认不启动证明。需要新的人类明确恢复授权。原10月25日checkpoint不可修改，本次为新的独立快照。

1. 先读README、PROGRESS、CHECKPOINT、BACKUP_RECEIPT与NEXT_MODEL，检查冻结ref `checkpoint/freedman4d-frozen-20261030`。bundle和WIP内容的SHA256及verify结果以最终备份回执为准。
2. 保护现有87个worktree及全部WIP，不能reset、clean、强制checkout、删除锁或覆盖。原worktree列表、HEAD、retention refs、index/worktree/head补丁和每个非忽略WIP文件的content-addressed blob在本地备份目录。先比较当前字节，不能盲目套三份patch。
3. 优先沿现有共享Git。异机恢复到全新目录；用bundle verify后从冻结ref建立隔离工作树。不要覆盖原开发目录。本次只做bundle校验和文件hash校验，未演示另一台机器的全量重建。
4. 精确源scope和已编译回执路径在evidence/VERIFICATION.json及LAST_TASK。保留Lean4.35工具链、Mathlib固定版本、原DG/reference依赖。环境文件含绝对路径，迁移必须显式更新。只声明当前源/对象/回执的绑定，不把旧机器object成功当新机器编译。
5. 复用legacy缓存的原始source/receipt已固定快照。SmoothInverse原C3别名和PlanarRef import-only别名不能偷偷替换同名模块。不要在objects创建不完整DifferentialGeometry目录来遮蔽现有库。原同名模块实际来源要按environment和provider manifests追踪。
6. 19legacy模块是复用者，不声称本轮全部fresh/零警告；49个最终新源模块有成功零警告回执。若有实际新缺陷，定点修复并重编消费者；不要常规全库重编或哈希巡演。
7. 最新作者里程碑独立数学审查待做。未来恢复先补审查，再选真实framing/relative标准块瓶颈。所有旧任务ID/READY/ACTIVE仅历史，不能自动复活。
8. 应用heartbeat已PAUSED，旧launchd/外部队列保持关闭；新模型不能偷偷启用付费API、更换账户、取消provider限制或全局安全设置。源码权限保持，不代表当前有新派单。
9. 忽略缓存、工具链、账号凭据、部分运行日志和外部嵌套仓库仍在原机位置，备份不是机器镜像。任何未复制大文件/缓存会在WIP manifest excluded中明确列出。

