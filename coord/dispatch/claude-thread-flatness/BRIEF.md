# CL-003-THREADFLATNESS — actual original disk and quotient-image flatness

Claude existing worktree/branch. Family78fda8a4 and nullityf4ed17e7 received; no dailyreviewwait. Read only DesignThreadDisks, DesignDiskLemma81, FlatPersistence, IsFlatTwoCell definition and needed model charts. Write NEW research/git_claude/shrinking/ChartPlaneFlat.lean, DesignThreadFlat.lean, design-thread-flatness-build/, ownACK/handoff. Existing source frozen unless concrete producerchange justified and separatelyreported.

Exact producer:
```lean
theorem isFlatTwoCell_chartPlane {X : Type*} [TopologicalSpace X]
 (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source) :
 IsFlatTwoCell (e '' (relPlane ∩ solidTorus 2))
```
Then for original metricX,D,e,he and every i:D.ThreadDiskIndex, prove `threadDisk_flat : IsFlatTwoCell (D.threadDisk e i)` and `threadDisk_image_flat : IsFlatTwoCell (D.designQuotMap e he '' D.threadDisk e i)`. No hflat/desiredchart hypothesis.

Important actual geometry: IsFlatTwoCell is global openembedding φ:E4→X carrying standardplane x2=x3=0 intersectunitclosedball EXACTLY tooriginaldisk. Ambient=Angle×R×C, originaldisk θ=locθ0,y=cz,complexradius2. Construct genuine parameterization into a small openneighborhood of whole originaldisk insidee.source (compactness givesroom); partialchartalone doesnot suffice.

Persistence: use actual AMBIENT exists_ambient_homeomorph_disk at1473870d, then NearHomeomorphismRel.image_flatTwoCell. Do not substitute compact-corelemma81disk: originaldisk boundary touches coreboundary, noambient4chartfollowsinsideclosedcore. RootcaseuniqueD.N0, descendantsk+1.

Source Freedman1982 pp425–427 / txt2924–2940, model-side Step2. Supplies actualmodelhflat2 only; actual Freedmanα identification, secondquotient/Step3, arbitraryCasson, DETandPoincare notclaimed.

ImmediateACK and proofedit; official435compile+terminalstd3audit, exactproofcommit thenhandoff. Up to45minutes/12meaningfulcompiles thenexactresidual. Authorized listedfile/Bash/Lean/Git actions do notneedrootapply. Noaccount/paidAPI/publicpush/globalpermissions. DeepSeekDS040 genericnulltransport isdisjoint and notneededforyouralreadycompletedactualnullity; do notduplicate it. Codex owns actualdiskdifferential comparison.
