# DS092: one actual parallel sphere transverse to a finite ORIGINAL family

External DeepSeek owns ONLY /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-092-finite-parallel-transversality/.
Codex owns ambient normal-plane flow/isotopy in a disjoint scope. Do not duplicate it.
Real consumer: finite original attaching S2 family on the SAME actual regular
level must use ONE parallel belt sphere, not a different a_i for every sphere.

Pinned supplied geometry: Codex9f59128356590a590069fdde5be546b8472739ff /
handoffd77cd373; independent actual11 gate b7a6327c5c016d24bb2205bdaec9bfbfe088d635.
Existing objects and exact environment are supplied, do not rebuild them.
Read only the four brief mathematical modules SmallNormalRegularValues,
CompactNormalReadingCore, TransverseParallelSlices, and the Audit template
in /Users/zeng/Lean4D-worktrees/codex/research/git_codex/normal_tube_parallel_transversality/.

Implement FiniteNormalReadingRegularValues and FiniteTransverseParallelSlices
in namespace Poincare4D.NormalTubeParallelTransversality, with actual types:

X : Type, TopologicalSpace X, ChartedSpace (EuclideanHalfSpace 4) X,
IsManifold (realHalfSpaceModel4) infinity X, T2Space X; use actual notation
(Rpartial4) as in existing sources; do NOT require Boundaryless X.
r:Real, hr:0<r, O:Opens X,
T: NormalSphereProduct r diffeomorphic[NormalProductModel,realHalfSpaceModel4] O,
iota:Type, Fintype iota, f:iota->CellBoundary3->X,
hf:forall i, ContMDiff (I(Real,E2)) (realHalfSpaceModel4) infinity (f i).

1. exists_small_common_regular_normal_value {epsilon>0}:
exists a:NormalBall r, norm(a.val)<epsilon and
 forall i v:normalDomain O (f i) (hf i),
 normalReading O T (f i) (hf i) v=a.val ->
 Surjective (mfderiv (I(Real,E2)) (I(Real,E2))
  (normalReading O T (f i) (hf i)) v).

2. exists_small_common_finite_transverse_parallel_slice, additionally each
Cf i:ContinuousNormalFrame(f i): exists SAME a with norm<epsilon and forall i,
 true MeetTransverseAt (normalSlice O T a) (f i) at all actual meetings,
 literal parameter set {q:S2xS2 | normalSlice O T a q.1=f i q.2}.Finite,
 and literal POINT intersection(range normalSlice intersect range(f i)).Finite.

Essential proof: delta=r/2; for each i use the actual compact normal-reading
core and actual Sard, obtain critical-value bad_i of volume zero; FINITE
union also null. Choose ONE a in positive ball min(epsilon,delta) outside
the union, so it is regular for ALL i. Do not combine separate existence
theorems (their witnesses need not coincide). Empty finite family must work.
Then for each i use real parallel_slice_transverse_of_regular_value and
parallelSliceFrame / actual finite meeting consumers. All are supplied.
No new regular-value/transversality/rank/finite-set/desired-slice premise.

Only these two substantive modules + all-owned safety/axiom Audit. Real source
early, actual compile next; <=40toolsteps/20min. Use precreated environment.json
and build.py (host setup only, not mathematical authorship). No old library,
full-project scans or boilerplate wrapper forest. No global common level or
family producer is claimed, only this precise conditional finite-family
geometric theorem. No ambient-isotopy, framing-extension, signs, Whitney,
DET/cancellation/properproduct/Poincare claim. Standard3/no sorry/axioms only.

Finish READY_FOR_COMMIT.json with literal scoped sources/sha256, every small
source/report/receipt/log in files (NO objects/caches), actual successful
terminal command/cwd/UTC/logpath/logsha256, and next_step naming Codex ambient
isotopy consumer. Host handles Git; no Git mutation or outside-scope writes.
