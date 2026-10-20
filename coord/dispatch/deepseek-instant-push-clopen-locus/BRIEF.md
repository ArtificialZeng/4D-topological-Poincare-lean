# DS116 — clopen original closed-tail component loci

DS115 genuinely proved its topology module and host committed e1da8067f40d37c625e021314bf5465fac2ff270. Root actual native instant push is committed9a4fbf76fd9f54cb2fca9252ce955f1ddb7a70dc. This successor must consume DS115, not reprove it.

Exclusive new scope research/git_deepseek/DS-116-instant-push-clopen-locus/, one mathmodule InstantPushClopenLocus.lean +Audit. Namespace Poincare4D.InstantPushClopenLocus. Imports InstantPushComponents and Mathlib.Topology.Connected.LocallyConnected. Context {X:Type*}[TopologicalSpaceX][LocallyConnectedSpaceX], A B:SetX, hA:IsClosedA,hB:IsOpenB,hBA:B⊆A,H:C(I×A,A),h0:∀z,H(0,z)=z,hpos:∀s:I,0<s.val→∀z:A,(H(s,z):X)∈B.

Prove with EXACT hypotheses, no new component/quotient/topology certificate:

1. `component_eq_preimage_endpoint_component` (x:A):
connectedComponent x = (fun z:A => (H(1,z):X)) ⁻¹' connectedComponentIn B (H(1,x):X).
2. `isClopen_component_of_instant_push` (x:A): IsClopen(connectedComponent x).
3. `isClopen_compact_component_locus_of_instant_push`:
IsClopen {z:A | IsCompact(connectedComponentIn A (z:X))}.

All auxiliary lemma statements must be honest derived helpers; do not add the desired preimage/clopen/locus statement as input. Do not infer LocallyConnectedSpace A merely from global components being open: that stronger conclusion is not requested and does not follow just from global component openness.

Proof route / existing APIs:
- F:A→X :=funz=>(H(1,z):X), continuous by continuous_subtype_val.comp(H.continuous.comp(continuous_const.prodMk continuous_id)).
- Forward1 is DS115 `InstantPushComponents.positive_time_mem_B_component H hpos x.val x.property z hz 1 (by norm_num)`. Exact own source /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-115-instant-push-components/InstantPushComponents.lean lines40–95. Do not reimplement it.
- Reverse1: H1z belonging to Bcomp(H1x) gives equality Bcomp(H1z)=Bcomp(H1x), via connectedComponentIn_eq. DS115 component_eq_closure_of_instant_push at z.val and x.val then gives equality of the AMBIENT Acomponents. Rewrite each by connectedComponentIn_eq_image(z.property/x.property), or use membership in that image plus Subtype.ext, to conclude z∈intrinsic connectedComponent x. `mem_connectedComponent` and `connectedComponent_eq` are standard. Do not replace components by closure in the preimage itself.
- By hB.connectedComponentIn, Bcomp(H1x) is OPEN in X (LC X). 1 rewrites intrinsic Acomp into F-preimage of that open set, proving open. `isClosed_connectedComponent` always gives closed. Combine into IsClopen using its actual field order from Lean diagnostics.
- For3, component compactness is CONSTANT along intrinsic A components: use connectedComponentIn_eq_image and intrinsic connectedComponent_eq to obtain equality of ambient components. Each intrinsic component is now an open neighborhood. Thus the compactness locus and its complement are both open: for each point use its own whole component as an open neighborhood contained in the respective locus. `isOpen_iff_mem_nhds` and `IsOpen.mem_nhds mem_connectedComponent` plus Filter.mem_of_superset suffice; no new framework or component-quotient instance. Closedness from open complement. Third statement does NOT assert compactness of the union in arbitrary X; actual root uses filled-hull compactness separately.

Real consumer: A={original g>=a}, B={g>a}, actual same-W instant push. Compact/noncompact closed-tail components become relatively clopen, allowing deletion of compact components while retaining actual collar pieces. This is Freedman1982 p440 first improvement, not physical-end component injectivity, a handle exchange, DET or full Poincare. Root owns actual-level specialization and hull/interior set formula separately. You must not modify root producer.

FIRST TOOL create own draft/environment/build from existing DS115 (prepend own objects; retain DS115 objects and unchanged complete environment), compile actual proof. No repo census or source-location search; all exact providers above exist. No dependency rebuild. Save final six steps for first all-ownedstd3/safety Audit, REPORT, EXACT full-path READY manifest (dictsource_files/listfiles/full primary mathreceipt/build + next_step). Follow DS115 successful handoff schema. No Git/index/Engine/otherwriter source edits, accounts/model/payment/API/security changes. Bounded actual compiler fixes only, no unchanged retry.
