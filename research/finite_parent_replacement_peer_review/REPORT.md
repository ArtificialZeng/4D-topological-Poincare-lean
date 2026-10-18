# Independent review: actual finite-kink parent replacement

**Verdict: PASS.** Reviewer: `cell_stretching`, independent of the two reviewed sources' root author. Both complete proof sources and all their declarations were read. No author, dependency or canonical proof source was edited.

Official fresh-source verification is recorded in `evidence/verification.json`. The commands are reproducible with:

```sh
python3 research/finite_parent_replacement_peer_review/verify.py
```

The gate rebuilt five raw research dependencies followed by both reviewed sources into this peer's `objects/`, then queried all **21** public declarations. None of the author's research objects were used. All seven full-source compiler logs are empty; all eight stages, including the query stage, exit 0 with no warnings. All 21 declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The exact 5,119 recursive import-header source closure and all recorded configurations/provenance comprise 5,159 hashes, unchanged before and after. Forbidden-token and unresolved-import checks are empty. Frozen author source hashes agree exactly.

## Reviewed sources

| Source | Public declarations | Frozen SHA256 |
|---|---:|---|
| `research/finite_parent_replacement/ParentSDRReplacement.lean` | 7 | `d56b5499ab0cc8b36033004b5f13222aa52b4abe7e07955e2d1401718672541f` |
| `research/finite_parent_replacement/FiniteKinkParentReplacement.lean` | 14 | `65054621c6f42a0fab41d6e283a1cf7d0f67b9e0c06da776e0cf1b8f7323bdbc` |

The author's final gate also reports PASS on these exact two hashes and the same 21 declarations. `review-completion.json` records this comparison.

## Complete semantic assessment

`ParentSDRReplacement.marking` is the actual composition of the supplied strong deformation retraction with the original attaching map. `attachingHomotopy` (lines 18–20) uses the actual SDR's joint homotopy, with direction from the original map `f` to `inclusion ∘ retraction ∘ f`. Thus the initial attaching map is arbitrary: landing in the retract is a consequence of this construction, not a new hypothesis.

`spanEquiv` (lines 24–27) first consumes the proved homotopic-attaching-map Span equivalence and then the seam-fixed SDR descent. This resolves the seam compatibility before descending the parent homotopy. The four child/parent formulas (lines 29–46) correctly say that the original B branch stays unchanged, the parent moves by the actual retraction, and the inverse includes the smaller parent. The result is an equivalence of actual double mapping cylinders. It does not assert arbitrary ordinary-pushout homotopy invariance, nor require either attaching leg to be a homotopy equivalence or injective.

In `FiniteKinkParentReplacement`, `coreMark`, `graphMark`, `projection`, `inclusion`, and `pinchedMark` (lines 21–38) are explicit composites of the already constructed whole-space-to-actual-core SDR, actual-core-to-real-axis-image SDR, and actual interval-quotient homeomorphism. The homeomorphism is used in the correct inverse direction for projection and forward direction for inclusion. No recognition or contractibility data is added as a structure field or premise.

The finite `spanEquiv` (lines 40–46) consumes those two genuine SDRs and then transports the parent by the homeomorphism. Its four exact formulas (lines 48–65) match these explicit projection/inclusion maps and retain the original child B coordinates. `PinchedModel` still contains the actual whole Sigma-family of children and the actual projected attaching map; it does not replace a disconnected child family by a connected space or claim that this attaching map is an equivalence.

`nextEquiv` (lines 74–81) starts from the actual ordinary finite-child attachment, using the inverse of the proved marked cylinder-absorption comparison before the parent replacement. Its parent formula (lines 84–104) is exactly `lower ∘ projection` on every actual parent point. Its child formula (lines 110–131) is deliberately and correctly stated on the child obtained by applying the actual collar absorption to `mappingCylinderOriginal b`. The argument uses the comparison homeomorphism's exact child formula and its actual inverse. It does **not** claim identity on the unabsorbed child collar or on the whole cylinder interior.

All parameters remain arbitrary: every finite n, every sign, arbitrary child counts, and zero child counts are allowed. In particular, n = 0 introduces an empty family of kink attachments, not a hidden nonempty index premise; the full outer tails in `PinchedInterval 0` remain present. No positivity assumption on n or child counts appears in the reviewed theorem contracts.

## Dependency and scope checks

The five raw dependencies were compiled from complete source, in order: `ParentSDRAttachment`, `JointRetracing`, `ParametricAdjunction`, `HomotopicParentAttachment`, and `SpanParentHomeomorph`. The latter's actual `Homeomorph.Quot.congr` keeps the whole child mapping cylinder and moves the parent through the genuine parent homeomorphism. Its source was also read; no assumed quotient comparison is concealed there. The joint cancellation and two quotient descents used by the homotopic attaching-map theorem were previously independently reviewed; this gate nevertheless rebuilds their complete sources into fresh peer objects.

No defect or required source repair was found. This batch gives the actual ordinary finite attachment a concrete pinched-parent **homotopy model**. It does not identify that model with R4 or with a Casson handle, prove preferred framing, or finish the original 4D recognition task.
