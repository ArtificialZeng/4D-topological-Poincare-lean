# Independent review: loop-map calculus and finite open-star generation

Verdict: **PASS**. Reviewer: `geometry_replacement`, independent of author `cell_stretching`. No author, canonical, previous frozen source, or historical delivery archive was edited. The completed author gate and final source-freeze were checked before this independent run.

## Frozen sources

| Source | SHA-256 | Public declarations |
| --- | --- | ---: |
| `LoopMapTriviality.lean` | `34a0ad74c4d6b32846bca196d906df229b322f79aff640969671db439dc9d543` | 12 |
| `OpenCoverLoopTriviality.lean` | `c8f28dbc159a8835f5382aaf991ff5a01a93c17c68b7162929c96c642c3324bd` | 7 |
| `FiniteStarLoopTriviality.lean` | `ffa08a06e79cba9833d0a2e3637901819f788aac1681b00f1f726efcff3200c5` | 2 |

All three final source bodies were read in full. The final changes to the foundation/binary sources were also reread: removal of an unused larger import and theorem whitespace cleanup preserve the proof contracts. The underlying actual `fundamentalGroup_isPushout` theorem in the ported reference and the actual map-nullhomotopy-to-loop-nullity interface were inspected; their identities are recorded in `semantic-read-hashes.json`.

## Semantic findings

`KillsPi1 f` is the explicit statement that the actual induced fundamental-group homomorphism is trivial at every source basepoint. It is not a constructor field, freeness assertion, generation hypothesis, or connectivity hypothesis. The map-composition lemma is proved on the wrapped endomorphism/path quotient using the actual composition law. Its pre/postcomposition consequences retain the correct basepoint image. Conversion between loop homotopy and class equality uses the actual path quotient. The free-homotopy invariance proof composes the displayed free homotopy with the actual circle map of each loop, then uses the proved free-circle/based-loop equivalence; it does not falsely regard an arbitrary moving-basepoint homotopy as relative endpoints.

Change-of-basepoint naturality is checked through the actual fundamental-groupoid functor and conjugation, so all-basepoint triviality follows from one basepoint only under the displayed path-connectivity assumption. For a Sigma source, a continuous loop factors through one component because the interval is connected. The resulting component path has identical endpoints by Sigma injectivity, and its exact mapped path is used. No connectedness of the entire disjoint Sigma is assumed.

The binary open-cover theorem invokes the genuine based Van Kampen pushout from the reference repository. Its `hom_ext` compares the actual induced global group homomorphism with the trivial homomorphism; the two restriction equalities follow from the actual subset-inclusion maps and proved basepoint equalities. Both sets and their overlap must be path connected. Simple connectivity of the overlap is not assumed, so this remains applicable to a solid-torus trace. The all-basepoint result genuinely derives path connectivity of the union from the actual cover and a nonempty overlap, then transports across paths. The nested-subspace homeomorphism has explicit continuous inverse maps, allowing the same theorem on a union subspace without confusing ambient and subspace topology.

The finite-star result is a true induction on the finite index set. In the successor case, disjoint leaf sets prove that the intersection of the previous union with the new leaf equals precisely its intersection with the central set. Thus the actual binary theorem applies with the supplied path-connected central/leaf/overlap spaces. The zero case is exactly the central set. The general finite-index version uses a genuine enumeration equivalence, proves equality of the unions, and transports the final subspace statement to the whole ambient set. It introduces no graph-generating set or unproved free-group rank.

## Scope

This batch proves actual loop-map elimination for genuine binary and finite-star open covers, together with its necessary map and basepoint calculus. The geometric hypotheses on the open sets are explicit and used. It does **not** itself construct those open covers for the actual Span or ordinary adjunction, and therefore does not yet prove arbitrary-depth branching whole-stage loop killing, simple connectivity of the infinite branching tower, framing, Casson standardness, or the Poincare endpoint. The pending actual-cover consumer must establish those geometric hypotheses rather than supply the desired generation conclusion.

## Fresh independent gate

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All three complete frozen source files were independently recompiled in dependency order to this review directory's own fresh objects. No author object was used. Every source log is empty: zero diagnostics and zero warnings.

All **21** public declarations (12 + 7 + 2) were independently enumerated, with leading indentation accepted, and matched the author's complete declaration manifest. All 21 `#print axioms` queries ran against the fresh independent objects. Only `propext`, `Classical.choice`, and `Quot.sound` occur. No forbidden proof token or unresolved import occurred.

Actual recursive import-header traversal resolved **3441** Lean source files. Together with package/configuration/provenance records, **3480** hashes were identical before and after. The final three frozen SHAs match the source-freeze and author gate. `evidence/fresh-object-hashes.json` identifies the independent objects.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/declarations.json`, `evidence/environment.json`, all three complete-source logs, `evidence/all-public-axioms.log`, and before/after source hashes. Replay from the workspace root: `python3 research/finite_adjunction_group_generation_peer_review/verify.py`.
