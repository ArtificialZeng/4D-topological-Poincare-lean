# Consultation 012 — S2 原始证明与当前实际消费者

按用户“约每小时或实质进展”授权，本次因找到并读到完整 Lashof 原证明、锁定 S2 深层输入而追加有界审阅。继续 Opus5.5 最高思考，fast mode 关闭。请只写新的 `research/claude_guidance/consultation-012.md`；不要改 Lean、状态文件或旧审阅。不必重跑编译，也不重审已经完成的全部 S1。

当前客观状态：S1 已闭合；主线现579模块，13,438全部canonical声明公理审计PASS，默认Lake build exit0/5385jobs。新四源只是实际formal seed、pullback germ及条件S2消费者，**没有证明S2**。验证在 `formal_immersion_seed/integration/verification.json` 与 `lake-build.json`；默认构建有975 import advisories+7旧库warning，非零warnings。

请核对三件会影响下一步的事，区分已证事实、存在的缺口与推测：

1. 原文与当前输入是否准确匹配？完整Aarhus pp282–355在 `research/parallel_codex/open_smoothing_source/sources/`，报告与SOURCE_MANIFEST标页码/哈希。重点pp293–297的Lees定理、pp304–309一般open情形、pp310–321 B/C。实际三源在 `research/parallel_codex/formal_immersion_seed/`：S1产生覆盖任意f的真实BMR，pullback+(已证6.4)实际产生τP≃germ f*τR4，`ActualPunctureOpenImmersionInput`保留真实未证实现原则。常值f只作种子，输出g可以改变f，不要求proper/全局单射/满射。soft hypotheses由原h,p供给。局部同胚拉回smooth atlas复用真实参考 `CoveringAtlas`，在 `local_homeomorph_smoothing/` 独立fresh2通过。

2. Lashof这条证明对Edwards–Kirby的依赖究竟是什么？原文TheoremC/Ch4似乎调用embedding空间的变形/局部可缩。请按原页指出：哪些是此证明路线的明确依赖，哪些尚未证明可省，不能据此宣称“所有S2证明都必须”某路线。尤其之前Freedman相对shrinking消掉Cor7.1只解决Casson装配中的一处依赖，不能自动断言整个新S2路线也不再涉及E–K或torus trick。

3. 当前分工是否消费真实深输入，而有新的前提遗漏？微丛侧正在做LeesA的initial-face lifting，`microbundle_relative_lift/FixedFaceIntervalLift.lean`已实际构造端点整纤维固定的lift（不是fixedface输入），后续带给定初值的完整提升在做；没有宣称一般closed-X相对A/Kan fibration已证。Casson侧按照 `casson_design_realization/NEXT_DEEP_INPUT_REVIEW.md` 攻任意n个kink的实际corrected marked pair，n0/n1已有真见证，n>1在做实际分块/粘合；没有把任意n子家庭误当父块已标准。

只给至多三项有原文或精确签名依据的遗漏/建议。不需要给新的完成度百分比，不把参数重命名或source数量当数学节点关闭。主控保留路线选择责任；如果上述选择没实质问题，请直接说明，避免另起未经文献支持的捷径。
