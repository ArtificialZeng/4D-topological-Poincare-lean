# Independent bounded review: actual finite retained closed tails

**PASS for the exact finite ambient retained-tail chain.** No semantic defect was found in the reviewed theorem statements or proofs. This is an independent bounded source/receipt review, not a new compilation, a whole-project audit, or an assertion that the original Poincare theorem is complete.

Reviewed by the Codex common-level subagent, who did **not** author DS119, DS120, DS121, DS122, or `ActualRetainedTailFiniteComponents`. I did author older retained-component deletion/compact-region prerequisites and the separate controlled-end-path consumer. Those dependencies are disclosed; I did not independently re-prove or self-review them here. My own end-path theorem is outside this report. Only this new REPORT.md was written; no Git/index/Engine, mathematical-source mutation or build was performed.

## Exact accepted scope

For the SAME original `R : OriginalRealization U` and `n : ℕ`, under the existing original ambient topology/manifold assumptions, the actual consumer proves:

```lean
original_retained_component_isClopen (x : retainedSet R n) :
  IsClopen (connectedComponent x)

original_retained_component_meets_frontier
  (hproper : retainedSet R n ≠ Set.univ) (x : retainedSet R n) :
  (connectedComponentIn (retainedSet R n) x.val ∩
    frontier (retainedSet R n)).Nonempty

original_retained_finite_components :
  Finite (ConnectedComponents (retainedSet R n))
```

The final finiteness theorem has no extra desired finiteness, openness, local-connectedness, frontier witness, quotient surjectivity, collar or homeomorphism input. `hproper` occurs only in the separate frontier-meeting theorem; the final finiteness theorem handles the whole-space case internally. `retainedSet R n` remains the literal original closed-tail noncompact-component predicate in the SAME native capped W. No function, level, physical end, ambient topology or original R is replaced.

## Semantic checks

1. **DS121 proper closed component/frontier argument — PASS.** `ClosedComponentFrontier.lean:21` assumes connected ambient X, closed S, S≠univ, x:S, and intrinsic openness of this particular component. If its ambient carrier C missed frontier S, `self_sdiff_frontier` gives C⊆interior S. The subtype-open component is S∩V for an ambient-open V, hence C=V∩interior S is ambient open. The subtype inclusion is a closed map because S is closed, so C is ambient closed as well. C is nonempty because it contains x, and ambient connectedness forces C=univ, contradicting properness. There is no implicit local connectedness of S, compactness assumption, or supplied frontier witness. Empty S causes no false witness because x:S is an explicit input.

2. **DS122 genuine inclusion and quotient map — PASS.** `FiniteClosedComponents.lean:21` proves frontier S⊆S using `frontier_subset_closure` and actual closedness of S. It constructs the literal inclusion `i : frontier S → S` with unchanged ambient values and proves continuity by subtype continuity. Its `Quotient.lift` is well defined because continuity maps a connected component into the connected component of its image; the proof explicitly converts component equality/membership to `ConnectedComponents` equality. For each target quotient class mk x, DS121 produces an actual frontier point y in the component of x. `connectedComponentIn_eq_image` and subtype extensionality identify the representative i(y) in x's intrinsic component, proving surjectivity. `Finite.of_surjective` is applied only after that proof. No unrelated quotient, desired surjection, component-identification certificate or target finiteness appears as input.

3. **DS119 original level and retained fibre — PASS.** `OriginalRetainedFrontierFinite.lean:26` constructs the existing actual full-level halfspace atlas using the SAME original native regularity and both original boundary regularity clauses; baseline equalities identify the original restricted functions. The model is the real 4D halfspace, so physical-end points are retained and no boundaryless-level assumption is made. The literal full level is compact as a closed subset of the original compact sublevel. The retained locus in this level is actually clopen by the existing original retention theorem: closedness gives compactness, openness in the actual locally connected full level gives local connectedness. Compact plus locally connected is used for connected-component finiteness, not an unjustified assertion about path components.

4. **DS120 point-preserving transport to literal ambient frontier — PASS.** `OriginalActualFrontierFinite.lean:26` defines both directions of the homeomorphism between the retained full-level fibre and `frontier (retainedSet R n)` from the exact original frontier identity. Its forward value is literally q.val.val (`:63`), its inverse uses the SAME retained-membership and SAME level equality conjuncts, and both inverse laws are subtype extensionality. Both directions are genuinely continuous for the inherited subtype topologies. Compactness and local connectedness are transported to that literal frontier before the finite-components instance is applied. There is no local-germ/whole-frontier ambiguity and no supplied transport homeomorphism premise.

5. **Actual component openness supplier — PASS.** `ActualRetainedTailFiniteComponents.lean:31` gives only ambient W its existing local-connectedness instance. It internally constructs the actual original instant push from A={g≥level} into open B={g>level}. The directly checked DS116 `InstantPushClopenLocus.isClopen_component_of_instant_push` obtains each intrinsic A-component as the continuous time-one preimage of a B-component; openness follows from B open in locally connected ambient W. It does **not** assume local connectedness of A. The private helper `intrinsic_component_eq_preimage` derives subtype component carriers by the injective subtype inclusion. The actual `retained_component_eq` then makes the retained intrinsic component exactly the preimage of its old A-component. Thus the component-open premise is produced internally, rather than assuming local connectedness of the retained closed subset. Nonemptiness of an individual component follows from its explicit x; the prior actual retained-tail nonemptiness theorem remains available but is not smuggled into a generic empty-set claim.

6. **Actual final assembly, including S=univ — PASS.** At `ActualRetainedTailFiniteComponents.lean:73`, SAME-W connectedness is obtained from the original R. If S=univ, its whole-space subtype is connected and its connected-component quotient is subsingleton, hence finite; DS121/122 properness is not falsely applied. Otherwise DS120 supplies the exact literal-frontier finiteness instance and DS122 consumes the proved S-closedness, properness and intrinsic component openness. The final type remains `Finite (ConnectedComponents (retainedSet R n))`. Neither SC(W)⇒SC(level) nor an assumption about actual level fundamental groups is used.

## Existing compiler/audit evidence independently checked

I read the successful raw receipts, source and audit policies/logs and checked current hashes of these bounded mathematical/audit sources, corresponding objects, logs and environment files against those receipts. All bindings passed. I also checked the actual consumer's seven `DEPENDENCY_BINDINGS.json` entries against their existing successful source/receipt/object hashes, including DS116 and the genuine original instant-push/retained-component producers. No dependency was recompiled or globally hashed.

The five named target modules have **25 all-owned audited declarations total**: DS119 4; DS120 **15** (5 public declarations plus 10 generated homeomorphism proofs); DS121 1; DS122 1; actual consumer 4 (3 public declarations plus the private component-preimage helper). Their existing all-owned audits enumerate declarations by owning module and check transitive axioms against only `propext`, `Classical.choice`, `Quot.sound`, while rejecting owned axioms and owned unsafe/partial/implementedBy declarations. This count and safety statement concern these target modules, not a fresh whole-library safety audit. All corresponding audit receipts are exit0 and current-source-bound.

The DS119 and DS120 mathematical logs contain only the already-reported style linter warnings (`haveI`/`letI`); they are **not empty**. DS122's mathematical log contains its deliberate `#print axioms` output; it is not empty either. DS121 math002 and the actual consumer math002 have empty logs. Historical failed/earlier drafts are not counted as final successful-source verification.

## Exact source and receipt pins

### DS119

- Commit provenance: `b0113d7cc0b3a271f4c8082f2591d75f1d5edfd8`.
- Mathematical source: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-119-original-retained-frontier-finite/source/OriginalRetainedFrontierFinite.lean`; SHA256 `83e18bc97336b8b02a3ed78928f65b3d85c50778397e8c37a5c2e4fa7260c061`.
- Successful math receipt: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-119-original-retained-frontier-finite/build/OriginalRetainedFrontierFinite-002.json`; SHA256 `622cccd9eaa1c63df204646c7a280d7d55c9ad962394e051a3dff80aafd680ec`; exit0, source stable. UTC `2026-10-20T12:26:57.438107+00:00` to `2026-10-20T12:27:06.871590+00:00`.
- All-owned audit: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-119-original-retained-frontier-finite/build/Audit-001.json`; SHA256 `c96db0b38f5b3856026834d64a829ec92aa74ca03bf65da2f010a17a351d9f5d`; exit0, **4** owned declarations. Audit source SHA256 `43b22b7c85c1a498dba53daf3d2b11b0996a433fb171bb8c0e812538495a18bf`.

### DS120

- Commit provenance: `da148d661cce751630e5011d5ec9c544eb96259e`.
- Mathematical source: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-120-actual-frontier-transport/source/OriginalActualFrontierFinite.lean`; SHA256 `421b369680100815c74c951053a54d8d81d2f385d5b09812703790831686cc9b`.
- Successful math receipt: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-120-actual-frontier-transport/build/OriginalActualFrontierFinite-001.json`; SHA256 `797c9026bca9c284a93ae5abc92ea16b922438aa90cf323245b0b1f0ea75a10f`; exit0, source stable. UTC `2026-10-20T12:42:41.132299+00:00` to `2026-10-20T12:42:47.788320+00:00`.
- All-owned audit: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-120-actual-frontier-transport/build/Audit-001.json`; SHA256 `c1189b4844474ae51dfab5cd08312729d46603018727d44e31b9d680b83126f5`; exit0, **15** owned declarations. Audit source SHA256 `16b00c1b692c71bfc83c73d76e2f823b34fb5de3063bc2d5270fa90f5146b431`.

### DS121

- Commit provenance: `6d63910acea382b4b0f88154e80a29a96cf3e903`.
- Mathematical source: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-121-closed-component-frontier/source/ClosedComponentFrontier.lean`; SHA256 `15404119d5ab90223854b492223e98e49d2fc77ff2d34cb7f11d4d72aeab8c07`.
- Successful math receipt: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-121-closed-component-frontier/build/ClosedComponentFrontier-002.json`; SHA256 `25901f24beea7e798275546232b822bf0565a4020ba51bbb84438f61aebeb68e`; exit0, source stable. UTC `2026-10-20T13:00:28.532826+00:00` to `2026-10-20T13:00:31.098485+00:00`.
- All-owned audit: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-121-closed-component-frontier/build/Audit-001.json`; SHA256 `7c6f7f36348f188d7e2d167e387da1660d4936b2d36ec1ad76c43a7157f46deb`; exit0, **1** owned declarations. Audit source SHA256 `cd212335fc2d704a5bcedb506a6c56e59f56dcc4fd1d3834bae02964bb354324`.

### DS122

- Commit provenance: `3708cafa (parent-supplied abbreviated commit; no Git lookup performed)`.
- Mathematical source: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-122-finite-closed-components/source/FiniteClosedComponents.lean`; SHA256 `18515243cdd13dae21475b715f8fe365f9e7af6cda6dce3a53e65ee55cdd2295`.
- Successful math receipt: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-122-finite-closed-components/build/FiniteClosedComponents-002.json`; SHA256 `db387ef316bbf96dc7bb3c422d736681cbd1a213bf38d8d7f6aad1fdff3518d9`; exit0, source stable. UTC `2026-10-20T13:08:15.760409+00:00` to `2026-10-20T13:08:18.154375+00:00`.
- All-owned audit: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-122-finite-closed-components/build/Audit-001.json`; SHA256 `b42d371c813cce6ad9b1f70ccf41525afd885618ff72d43ac91e9bb394f6ef12`; exit0, **1** owned declarations. Audit source SHA256 `bda0e25c33e1d428fc45e44d5bf2542e507e20c4ae4ed28f00a5ba598d4c322b`.

### Actual consumer

- Commit provenance: `301e32598b2bb69703c9ae85b9f7d47af6648cad`.
- Mathematical source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tail_finite_components/source/ActualRetainedTailFiniteComponents.lean`; SHA256 `6b7306d60dcb5e9be9c1629a8cf360be0662f7946cbb329cdbcebe10905b90ed`.
- Successful math receipt: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tail_finite_components/build/ActualRetainedTailFiniteComponents-002.json`; SHA256 `e65e15cc38b7eee179c22a15b78467a97933bfa6e99b75522112b3fbd3cc991b`; exit0, source stable. UTC `2026-10-20T13:09:42.953712+00:00` to `2026-10-20T13:09:54.164687+00:00`.
- All-owned audit: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tail_finite_components/build/Audit-001.json`; SHA256 `89829196e918b54f68456d45decf0fefa8b7571a5d33a1dafe585e00791ceb20`; exit0, **4** owned declarations. Audit source SHA256 `26c2f2d21b3c7f1ca4a09520dc70d4a7037f4980e7448b64fb5b59e5b5960dfb`.

## Explicit remaining boundary

**MISSING / OUTSIDE THIS PASS:** finiteness of components of either physical-end preimage `{p | bottom p ∈ retainedSet R n}` or `{q | top q ∈ retainedSet R n}`; same-stage π₀ injection from physical ends into the ambient tail; actual embedded/neat arc selection and disjoint normal tubes; relative index1 (5,4) handle-pair exchange and its controlled iteration; Whitney geometry, DET, cancellation and proper product. Ambient retained-tail component finiteness does not by itself imply physical-end component finiteness. No human expert acceptance or complete original theorem is claimed.
