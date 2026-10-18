# Independent review: CorneredSelfSeparation

2026-10-17. Reviewer: `cell_stretching`, independent of author `root`.

**FINAL PASS.** The entire frozen 67-line source and the full two immediate theorem implementations were read. Official Lean 4.35.0 independently compiled the reviewed source to a new peer object, after freshly rebuilding the raw cutoff prerequisite. Its sole public declaration has only the standard three axioms. No author source edits or mathematical repair suggestions.

- Reviewed source: `research/core_reembedding/CorneredSelfSeparation.lean`.
- Final SHA256: `1cd4f8f2836a5984d4584bb9a1aa0b1491df62783547d7538840965d225eab22`.
- Public theorem: `Poincare4D.CoreReembedding.CorneredSelfSeparation.exists_small_separated_doublePerturbation`.
- Fresh raw dependency: `CorneredCutoffPerturbation.lean`, SHA `1a584578f7326262a98690fa69221dfd3bd281cd0ebad4f8e364a7d9eb9e7e33`.
- Both fresh whole-source runs: exit 0, 0 diagnostic bytes. Axiom query: exit 0, only `propext`, `Classical.choice`, `Quot.sound`.
- Exactly one public theorem; no private helpers; no forbidden tokens after comment removal.
- 30 explicit source/object/config/checker hashes unchanged before/after; source agrees with the author's final three-module PASS record.
- Independent process session `60940` completed with exit 0.

## Exact hypothesis and conclusion audit

The source accepts an actually continuous map δ, smooth only on the open regular set O; a compact source S; a compact regular buffer K⊆O; and an open protected region P. The actual source cover is `S⊆P∪interior K`. On S∩P, the **old** δ must be locally injective relative to S; on K its true derivative must be injective. The two actual smooth compactly supported cutoffs have closed supports contained in S∩O, values in [0,1], and their union is disjoint from P. The regular-part immersion input is explicitly on S∩O.

The conclusion is correctly ordered:

```text
∃ η>0, ∃ r>0, ∀ v∈Ambient×Ambient, ‖v‖<η →
  [actual doublePerturb is continuous, smooth on O, immersive on S∩O,
   globally C0-close and fderiv-close by ε,
   all distinct coincident x,y∈S have r≤dist(x,y),
   and the full original germ is fixed outside the closed cutoff supports].
```

Neither η nor r is chosen after v. This is a uniform family theorem suitable for a later finite perturbation/selection argument, not a bound for one already selected map.

## Proof audit

1. Lines 45–48 derive continuity of `fderiv δ` on the entire compact buffer K from genuine smoothness on the containing open O. No derivative is requested at protected nonsmooth corners outside O.
2. Lines 49–50 apply `IsCompact.exists_pos_self_separation_of_eqOn_protected` to obtain a tolerance κ and a separation radius r **before** any perturbation parameter. The generic proof was also read: it uses old local injectivity on open P, actual compact-convex small balls inside the regular buffer away from P, a finite open cover, and a Lebesgue number. It does not infer global fiber uniqueness from local injectivity.
3. Lines 51–58 apply the actual two-cutoff theorem with error tolerance `min ε κ`. That prerequisite constructs the perturbation, its genuine relative smoothness, immersion stability, global estimates, and outside-support equality germs. It is not a desired-family input field.
4. Lines 59–65 provide exactly the generic separation theorem's three hypotheses: equality on S∩P follows from support disjointness and the actual outside-support germ; differentiability on K follows from K⊆O; the derivative estimate is below κ by the chosen minimum. This establishes the uniform whole-S separation, including pairs in protected regions and pairs crossing the cover.

The last rename to `hdisjoint` is mathematically appropriate. It is **not** `MixedTriplePosition.hprotected`: it only ensures the perturbation fixes the protected map, and says nothing about a pre-existing external mixed triple.

## Limits of the result

The old local injectivity near protected points and the actual regular buffer are explicit geometric inputs still requiring construction in an original Whitney-boundary application. They do not assume the final perturbation has the desired position, but they also are not proved from arbitrary corner germs here.

The theorem excludes near-diagonal distinct coincidences uniformly. It does not say there are no remote coincidences, does not produce finite E, and does not prove whole-source fiber uniqueness. A compact off-diagonal self-transversality/regular-fiber argument remains necessary for finiteness. Similarly, it does not construct normal boundary data or prove mixed-triple exclusion.

The global `fderiv`-difference estimate must not be read as global differentiability. At a nonsmooth protected point, equality of full germs yields equality of the `fderiv` values even if neither map is differentiable there. Smoothness and immersion are asserted only on O and S∩O respectively, exactly as the source states.

## Reproduction and evidence scope

Run from the workspace root:

```text
python3 research/cornered_self_separation_peer_review/verify.py
```

The checker uses its own fresh object directory first, with `mathlib_foundations/relative-self-separation-435/objects` before historical geometry paths. It freshly compiles `CorneredCutoffPerturbation` and then the reviewed source, and queries the new reviewed object. No author's `corner-compatible-separated-evidence/objects` or old target object is used. The raw dependency is a prerequisite rebuild, not an additional claimed independently audited public batch.

Cached prerequisite sources/objects, including RelativeSelfSeparation and CompactImmersion, are explicitly recorded. This bounded check is **not** a full recursive closure rebuild.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/whole-source.log`, `evidence/fresh-raw-CorneredCutoffPerturbation.log`, `evidence/all-public-axioms.log`, `evidence/environment.json`, and `evidence/scope-hashes-{before,after}.json`.
