# DS003 independent semantic disposition

Complete 225-line frozen source read; semantic PASS, formal peer gate pending.
Target source SHA 2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda.
This reviewer authored neither DS003 theorem. Root proposed the construction;
DeepSeek implemented the actual proof. This is Codex nonauthor review, not a
claim that DeepSeek/Claude reciprocally reviewed other project mathematics.

The main statement exactly retains arbitrary original ι, S and prescribed W,
with only T2/paracompact, closedness, LF, pairwise disjointness, open W and
S⊆W. Normality is genuinely supplied by Mathlib's
NormalSpace.of_paracompactSpace_r1Space, not an extra hypothesis. Nonempty ι
is split internally and the empty family is handled explicitly.

Lines64–102 construct point neighborhoods with closed control, and a genuine
precise locally finite refinement. Lines104–146 regroup by ORIGINAL membership
in each S i. Coverage of S i uses the fact that a refinement patch containing
p∈S i cannot have its label off the closed union or in a different S j.
The key LF regrouping is proved by a finite union of finite point-incidence
sets; it never assumes the grouped family is LF. Closure control uses LF of
the point-refinement restricted by the injective subtype index.

Lines149–166 form the closed union of all other S j using restricted LF,
then normal shrinking with closure inside G i∩W i minus that union.
Lines168–187 delete the other A closures; their union is closed because
LF passes to closures. This gives OPEN pairwise disjoint B i still containing
S i. Lines190–197 perform ANOTHER normal shrinking so the FINAL CLOSURES lie
in the pairwise disjoint B i. Thus the conclusion is stronger than merely
pairwise disjoint open sets; closure U i⊆W i and LF U are explicitly derived.

Lines208–221 apply the exact theorem to range(f i), using genuine
IsClosedEmbedding.isClosed_range. The consumer has the closed embedding,
LF range and disjoint-range hypotheses openly. It does not derive them from
properness alone, or construct embedded/flat rays or normal/product tubes.
The author source itself contains no explicit nonempty infinite example;
the peer may test an infinite discrete closed-image family separately.

DisjointCorridors_prev.lean is failed WIP and is neither imported nor compiled.
Only the final source is a target. Native Mathlib APIs inspected directly:
Topology/Compactness/Paracompact.lean precise_refinement and normal instance;
Topology/LocallyFinite.lean closure, closure_iUnion, isClosed_iUnion,
iInter_compl_mem_nhds and point_finite; Separation/Regular.lean normal shrinking.
