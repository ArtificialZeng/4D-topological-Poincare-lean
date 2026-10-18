# DeepSeek fast lane: source-grounded next tasks

Read-only scheduling/design snapshot, 2026-10-19. DeepSeek ref inspected:
`03a5bbf9151c9151586eb3302fd7326c8cee66e8` (`agent/deepseek`).
No proof correctness re-review, Lean run, Git mutation, Desktop operation or
registry change was performed. The recommendations below are proposed tasks,
not proved statements or new acceptance receipts. They intentionally do not
modify the current `original_puncture_whole_holes` author scope.

## Development does not wait for a per-module peer gate

The controlling policy is integration `docs/MILESTONE_VALIDATION.md:3–17`:
author-successful exact-source compilation is usable for downstream development;
independent semantic/kernel validation is concentrated at a substantive
milestone. Lines19–23 explicitly stop routine DS019/020 and whole-hole reviews.
`coord/handoffs/DEEPSEEK-CONTINUE-WITHOUT-REVIEW-20261019.md:7–9` gives the
same continuation instruction. This does not turn a candidate into VERIFIED or
waive final mathematical acceptance.

Concrete old wording still liable to stop development:

| Location in integration | Stale development blocker / smallest interpretation correction |
|---|---|
| `docs/ORCHESTRATOR.md:36`; `docs/ORCHESTRATOR_TASKS.md:33` | All prerequisite refs must be recursively VERIFIED before READY / dispatch. Keep formal acceptance semantics intact; a new development task may explicitly use a fixed author-compiled candidate and record pending acceptance. Do not silently falsify VERIFIED labels to make that possible. |
| `docs/GIT_TASK_INTAKE.md:110–113` | Only accepted prerequisite receipts release READY. This is the older automatic intake rule, not a reason for Desktop author proof work to stop under the newer policy. Any software change needs its own review; none is made here. |
| `coord/tasks/DS-015-GENERIC-PUNCTURED-FAMILY.md:5,22,32`; `DS-013-END-CENTER-CONTROL.md:98`; `DS-014-PUNCTURED-FAMILY-REVIEW.md:33` | Pending-family import prohibition and accepted-prefix-only/repeated full-gate templates. For new work use an exact compiled dependency plus its source/command/result boundary; rebuild only a dependency actually required by a real version/import conflict. Preserve these historical instructions/results rather than retroactively relabeling them. |
| `coord/tasks/DS-021-WHOLE-HOLE-REVIEW.md:11` | Routine fresh3 independent review was a previous dispatch. The new milestone policy expressly stops this class of repeated gate. Already completed evidence can be retained without rerunning it. |
| `docs/PROJECT_STATE.md:21–23,129–154`; `docs/PROOF_DAG.md:81,94–99` | Historical stage labels still describe old local-handle/seed frontiers. They are not live instructions to reproduce the now-authored center/tube/whole-hole chain. The original S2/relative-formal-realization gap remains real. |

Do not mistake the DS004 rule (develop now, wait only for *acceptance*) or the
boxshrink handoff's wait for a changing author snapshot as a general stop.

## Work already duplicated by the latest DS012 continuation

At the fixed DeepSeek snapshot:

- `ChainFull.lean:15–32` still takes Countable indices, an original chart and
  finite bad centers; its returned tubes are centered at the radialized
  `punctureMap u hu (H (q i))` and it returns tube LF/disjointness.
- `coord/handoffs/DS-012-WORKERS.md`, final “Remaining assembly step”, proposes a
  scaled split chart to manufacture new radius-one/two balls inside those tubes
  and then call `WholeOriginalHolesPushOff`.
- `PushoffBridge.lean:19–42` is just this new-chart conversion infrastructure.

This is not a next task for the current programme. It selects new holes and
does not supply the required identity with an already given family of original
holes. It also repeats the center/family/push-off assembly now present in
`OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff`.
No correctness verdict about those DS012 proofs is implied: the scheduling
problem is their consumer and duplication. Preserve these outputs; do not keep
expanding the split/new-ball bridge or ask another worker to review it first.

## Recommended queue: two tasks, not three artificial wrappers

### 1. Same-hole complement and actual partial-to-original regular-family transfer

Proposed exclusive scope:
`research/git_deepseek/DS-022-perforated-source-transfer/`.
Suggested sources: `OriginalPerforatedSource.lean` and, only if useful,
`OriginalPerforatedFrontRecovery.lean`.

Keep exactly the original geometric hypotheses of
`OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff`:
`[MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]`, original `p`,
`[ContractibleSpace P]`, `P := ({p}ᶜ : Set M)`, arbitrary index type and the
SAME original partial charts c, closedBall2-source, carrier disjointness and LF.
There must be no supplied ψ, fitted family, H, Countable, u, q, or new holes.

Produce the literal open complement and a genuine endpoint embedding:

```lean
∃ (U : TopologicalSpace.Opens P) (ψ : RegularFamily unitInterval P P)
    (j : C(P,U)),
  (U : Set P) = (⋃ i, c i '' Metric.closedBall (0:E4) 1)ᶜ ∧
  (∀ x, ψ.eval (0,x) = x) ∧
  (∀ t, Topology.IsOpenEmbedding (fun x => ψ.eval (t,x))) ∧
  Topology.IsOpenEmbedding j ∧
  (∀ x, (j x : P) = ψ.eval (1,x))
```

Then give the actual consumer for any parameter A and target Q:
`F : RegularFamily A U Q` yields `G : RegularFamily A P Q` with the exact
formula `G.eval(a,x)=F.eval(a,j x)`. This transfers a genuine partial
realization on the SAME perforated source to the original puncture without
assuming an already global actual front. A short terminal specialization takes
an actual `g : U → E4, IsLocalHomeomorph g` to an original
`P → E4, IsLocalHomeomorph _`; it must keep the partial g as an explicit
unclosed upstream obligation.

Real proof work: derive closedness of the original union from the compact
unit-ball images, source-controlled continuity and LF (obtained by inclusion
in the original radius-two carriers); derive U open; derive the puncture atlas
from its actual open-subtype topology; call the *actual* whole-hole producer;
use `ParametricManifoldEmbedding.regular_omission_of_slice_embeddings` and
`LashofSourceTransport.precomposeOpen`. No proof of manifold total regularity
or time pasting should be repeated.

Exact consumers/prerequisites inspected:

- `original_puncture_whole_holes/OriginalPunctureWholeHoles.lean:20–94`
  (current author successful compile; SHA
  `bf1943506e9cd882785a3fdc188531b8b1a45cf8cbfa54c468dd137691211e68`).
- `parametric_manifold_embedding/ParametricManifoldEmbedding.lean:98–123`
  already produces TOTAL regularity from joint continuity and slice injectivity.
- `cubical_index_one_handle/FlatSourceOpenTransport.lean` and
  `collar_germ_compression/SourceOpenTransport.lean:25` contain the existing
  `LashofSourceTransport.precomposeOpen`; choose the single contract identity
  selected by the downstream environment, not both legacy module identities.
- `spatial_horn_recovery_review/EmptyGermFrontRecovery.lean:27–56` already
  performs the two-stage restoration of an entire initial front. An optional
  specialization can feed the produced ψ/j into it, retaining its explicit
  actual f and perforated filler F. That is **not** an S2 existence proof.

This is a small but actual endpoint/consumer closure, not the hard missing
partial realization. Finish its author compilation, record the exact source and
remaining premise, and immediately continue to task2 without waiting for peer.

### 2. Relative fixed-point realization over the entire parameter subspace

Proposed exclusive scope:
`research/git_deepseek/DS-023-relative-point-realization/`.
Suggested source: `RelativePointRealization.lean`.

This is a bounded substantive piece of Lashof printed p300's relative point
comparison, using the already implemented actual canonical representatives.
It must not manufacture a global actual front or assert moving-base equality.

Let E be finite-dimensional real inner-product, A compact Hausdorff, M metric
and E-charted. Fix p:M, the ORIGINAL `f:C(A×M,E)` and genuine ORIGINAL

```lean
F : BundleMapRepresentative
  (pullback (tangentMicrobundle (E:=E) (M:=M))
    (ContinuousMap.snd : C(A×M,M)))
  (tangentMicrobundle (E:=E) (M:=E)) f
```

Let S:Set A be a prescribed parameter subspace (a standard horn is the intended
specialization), and let `g : RegularFamily S M E` be the old family only on
S, not a family on all A. The input compatibility is one actual common spatial
open O containing p, with, for every s:S and y:O,

```lean
tangentFibrePoint (E:=E) p s.val y.val ∈ F.source ∧
F.toFun (tangentFibrePoint (E:=E) p s.val y.val) =
  (g.eval (s,p), g.eval (s,y.val))
```

This is an explicit fixed-point formal/old-family germ witness. It is not a
claim that arbitrary formal data already agree, and it is not the desired G.
Produce U⊃p and `G : RegularFamily A U E` with total open embedding, all slice
open embeddings, the original center law `G(a,p)=f(a,p)`, and **one common**
open V⊃p, V≤U and V≤O, such that

```lean
∀ (s : S) (y : V),
  G.eval (s.val, ⟨y.val,hVU y.property⟩) = g.eval (s,y.val)
```

Keep the common fixed-point derivative-inverse output for this SAME G where
practical, including both actual source memberships, rather than selecting a
second realization. Add the literal specialization
`A = StdSimplex (Fin (m+2))`, `S = horn i`, with all horn parameters preserved;
this does not assume a whole-simplex regular filler.

The direct proof route is genuinely source-backed:

- `actual_point_germ_inverse/ActualPointGermInverse.lean:24–43` supplies G and
  a common V on which the produced actual d(G) equals the same original F.
- Its proof at :90–97 makes the second component precisely G(a,y).
  Compare `Prod.snd` with the input old-family pair, then intersect V with O.
- `local_formal_regular_realization/LocalFormalRegularRealization.lean:20–35`
  records the stronger literal F-value formula if this is the simpler route.
- The existing canonical `Microbundle/HornRepresentativeExtension.lean:441`
  produces an actual formal representative with whole-horn/source compatibility
  from its explicit formal data. Task2 provides a useful relative realization
  consumer once that compatibility is available; it does not assert the missing
  formal homotopy comparison or the entire A/B theorem.

Actual point-inverse source SHA
`b8af34cbf9fa753cabb39bfc939efc3773f4d319b1edade0446c4459c818b44c`;
local-realization source SHA
`ef2b26c3d505cf52fec11f99a911bf1d5c2143ba9ccb0c651def8d91fea000ea`.
No S-closedness is needed merely to consume an already common O witness; do not
add it as a hidden restriction. Do not replace that witness by unrelated
per-parameter germs.

## Queue discipline and true next gap

The author may work task1 then task2 on fixed successfully compiled inputs,
with one concise source/command/result/premise handoff after each. Do not
request routine independent gates or all-old-library hashes between them.
A real suspected defect or actual import-version failure is handled locally;
substantive acceptance remains one coordinated milestone check.

Do not dispatch another DS012 radialization, DS015 family, DS016 conjugation,
DS018 chart transport, DS019 normalization, DS020 countability, tube-ball split,
or replacement-hole proof. Their existing author results/actual combined
consumer should be reused. Root/proper retain the original-puncture whole-hole
source and its real combined compilation; neither task above edits that scope.

After these two tasks the actual partial spatial realization remains the hard
unclosed input: from the original formal data produce a local homeomorphism
on the complement of the SAME holes (or a proved containing open), with
compatible partial stages and the formal homotopy comparison. The existing
`OrderedProtectedGlobalization` still takes a global actual f, so it cannot
be silently used to create that f. No bounded third task is proposed until
that exact relative formal-to-new-core contract is fixed; this avoids replacing
it by another presumed-compatible-stage certificate. Neither recommendation
claims full B, S2, Casson standardness or the original theorem.
